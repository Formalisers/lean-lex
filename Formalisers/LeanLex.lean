/-
  LeanLex — a dictionary whose definitions compile (engine, v0.1).

  Two layers, kernel-separated:

  1. DEFINITIONAL layer: dictionary metadata (entries, signifiers, definition
     kinds, cross-references) with decidable well-formedness invariants, plus
     an object language (`Formalisers/LeanLex/Pilot.lean`) where the definitions themselves are Lean
     terms. Lean's kernel forbids circular definitions by construction, so the
     classical dictionary-circularity problem is structurally impossible here;
     the residue is an explicit, declared primitive basis (the Münchhausen
     trilemma resolved by honest axiomatisation, as in any formal system).

  2. DISTRIBUTIONAL layer: vector-semantics conjectures (word2vec-style
     analogies: a - b + c ≈ d) carried as data with evidence tag
     `.distributional` — the "rough semantic vectorial guideline" flag.
     The derivation machinery consumes ONLY `.proved` facts; the
     no-contamination theorem (`Formalisers/LeanLex/Pilot.lean`) proves distributional facts cannot
     leak into derived conclusions. Distributional conjectures are promoted
     only by the verifier: a single proved relation must map b↦a and c↦d.

  Honesty model: partial truth is carried as a weaker constructor (a graded
  definition, a `.distributional` evidence tag), never dressed up as a stronger one.

  Pure stdlib, Mathlib-free, Lean v4.36.0.
-/

namespace Formalisers.LeanLex

/-! ## § 1  Definition kinds — how much of the meaning is formal. -/

/-- How an entry's meaning is fixed.
    * `iff`        — full definition: the Lean anchor is necessary AND sufficient.
    * `necessary`  — the anchor states only necessary conditions (honest partial).
    * `sufficient` — the anchor states only sufficient conditions (honest partial).
    * `prototype`  — family-resemblance concept (Wittgenstein's "game"): no sharp
                     boundary exists; the entry is gloss-tracked, never claimed formal.
    * `primitive`  — declared bedrock: undefined BY DESIGN. Every well-founded
                     definitional system needs these (Lean's own are Pi types,
                     inductives, universes). -/
inductive DefKind
  | iff | necessary | sufficient | prototype | primitive
deriving Repr, BEq, DecidableEq, Inhabited

def DefKind.isFormal : DefKind → Bool
  | .iff | .necessary | .sufficient => true
  | _ => false

/-! ## § 2  Evidence — the wall between proved and distributional. -/

/-- Epistemic status of a semantic fact.
    `distributional` = derived from co-occurrence geometry of a NAMED model's
    embedding space. A guideline, never a premise. -/
inductive SemEvidence | proved | distributional
deriving Repr, BEq, DecidableEq, Inhabited

/-! ## § 3  Signifiers — the word-form side of the sign (L5b: sign =
    signifier + signified). One signified, many signifiers; multilingual
    sourcing is a first-class field, not a footnote. -/

structure Signifier where
  /-- Language tag: en / es / fr / it / la / grc / de / ja / coined. -/
  lang : String
  form : String
  /-- Tokeniser cost under a named model; `none` = unmeasured (never guessed). -/
  tokenCost : Option Nat := none
  /-- Zero-context comprehension check passed (the model glosses the form
      correctly with no definition in context). `false` = not yet checked. -/
  pretrainedChecked : Bool := false
deriving Repr, BEq, DecidableEq, Inhabited

/-! ## § 4  Entries and the dictionary. -/

structure Entry where
  /-- Stable kebab-case id of the SIGNIFIED (the concept, not the word). -/
  id : String
  signifiers : List Signifier
  defKind : DefKind
  /-- Fully-qualified Lean name anchoring the meaning (required when defKind
      is formal). The anchor IS the definition; everything else is courtesy. -/
  leanAnchor : String := ""
  /-- Ids of the concepts this definition is built from (its genus and
      differentiae). Must resolve; must be acyclic. Empty for primitives. -/
  refs : List String := []
  /-- Human courtesy gloss. NEVER load-bearing. -/
  gloss : String := ""
  /-- Where the meaning is declared: a citation (instrument and provision) or a document.
      Required for the legal terms (`Formalisers/LeanLex/LegalTerms.lean`); empty for older entries. -/
  source : String := ""
deriving Repr, BEq, DecidableEq, Inhabited

structure Dictionary where
  name : String
  entries : List Entry
deriving Repr, Inhabited

def Dictionary.find? (d : Dictionary) (id : String) : Option Entry :=
  d.entries.find? (·.id == id)

def Dictionary.ids (d : Dictionary) : List String :=
  d.entries.map (·.id)

/-! ## § 5  Well-formedness — decidable invariants. -/

private def hasDup : List String → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

/-- Every signified has exactly one entry. -/
def uniqueIds (d : Dictionary) : Bool :=
  ! hasDup d.ids

/-- Every cross-reference resolves to a real entry (no dangling genus). -/
def refsResolve (d : Dictionary) : Bool :=
  d.entries.all fun e => e.refs.all fun r => d.ids.contains r

/-- A primitive is undefined by design: no refs, no anchor obligation.
    A formal entry (iff/necessary/sufficient) MUST carry a Lean anchor —
    a formal claim without a kernel object behind it is theatre. -/
def anchorsHonest (d : Dictionary) : Bool :=
  d.entries.all fun e =>
    match e.defKind with
    | .primitive => e.refs.isEmpty
    | .iff | .necessary | .sufficient => e.leanAnchor != ""
    | .prototype => true

/-- Every entry names at least one signifier (a signified nobody can say
    is not a dictionary entry; it is an ontology node). -/
def signified (d : Dictionary) : Bool :=
  d.entries.all fun e => ! e.signifiers.isEmpty

/-- `target` reachable from `start` along refs within `fuel` hops.
    Structurally recursive on fuel, so the kernel checks termination. -/
def reaches (d : Dictionary) (start target : String) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match d.find? start with
    | none => false
    | some e => e.refs.any fun r => r == target || reaches d r target fuel

/-- No definitional cycles. (Lean's kernel already forbids cycles among the
    ANCHORS; this checks the metadata graph agrees with that reality.) -/
def acyclic (d : Dictionary) : Bool :=
  let n := d.entries.length
  d.entries.all fun e => ! reaches d e.id e.id (n + 1)

/-- Master well-formedness. -/
def wellFormed (d : Dictionary) : Bool :=
  uniqueIds d && refsResolve d && anchorsHonest d && signified d && acyclic d

/-- Grounding depth: longest ref-chain from an entry down to primitives.
    The formal analogue of "how many dictionary hops to bedrock". -/
def depth (d : Dictionary) (id : String) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    match d.find? id with
    | none => 0
    | some e =>
      match e.refs with
      | [] => 0
      | rs => 1 + (rs.map fun r => depth d r fuel).foldl Nat.max 0

/-! ### Grounding — which primitives does a word ultimately rest on? -/

/-- Order-preserving duplicate removal (structural; no termination obligation). -/
def dedupOn [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The primitive basis of an entry: every declared primitive reachable from it
    along `refs`. This is the dictionary-level analogue of `#print axioms` —
    the machine-derivable GROUNDING TRACE of a word. -/
def primitiveBasis (d : Dictionary) (id : String) : Nat → List String
  | 0 => []
  | fuel + 1 =>
    match d.find? id with
    | none => []
    | some e =>
      match e.defKind with
      | .primitive => [id]
      | _ => dedupOn (e.refs.flatMap fun r => primitiveBasis d r fuel)

/-- An entry is GROUNDED when its meaning bottoms out honestly:
    a primitive is grounded by declaration; a formal entry is grounded when it
    carries a Lean anchor and every reference is itself grounded; a prototype is
    NOT grounded, by design, because no definition exists to ground.
    So the ungrounded set of a well-formed dictionary is exactly its prototypes. -/
def grounded (d : Dictionary) (id : String) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match d.find? id with
    | none => false
    | some e =>
      match e.defKind with
      | .primitive => true
      | .prototype => false
      | _ => e.leanAnchor != "" && e.refs.all fun r => grounded d r fuel

def ungroundedEntries (d : Dictionary) : List String :=
  let n := d.entries.length
  (d.entries.filter fun e => ! grounded d e.id (n + 1)).map (·.id)

/-- Every entry claiming a formal definition really does ground out in the
    declared primitive basis. This is the honesty property the whole project
    exists to enforce: no formal claim floats. -/
def formalEntriesGrounded (d : Dictionary) : Bool :=
  let n := d.entries.length
  d.entries.all fun e => ! e.defKind.isFormal || grounded d e.id (n + 1)

/-! ### Polysemy and synonymy — properties of the signifier/signified mapping. -/

/-- Every (language, word-form) pair the dictionary binds. -/
def signKeys (d : Dictionary) : List (String × String) :=
  d.entries.flatMap fun e => e.signifiers.map fun s => (s.lang, s.form)

/-- Word-forms that resolve to more than one signified WITHIN one language:
    polysemy and homonymy, detected by a query rather than by vigilance.
    (Cross-language homographs are not ambiguity, so the key includes `lang`.)
    A term whose form appears here has failed the specificity test. -/
def ambiguousSignifiers (d : Dictionary) : List String :=
  let keys := signKeys d
  dedupOn ((keys.filter fun k => (keys.filter (· == k)).length > 1).map (·.2))

/-- Synonymy is two signifiers sharing a signified: just the entry's own list. -/
def synonymsOf (d : Dictionary) (id : String) : List String :=
  match d.find? id with
  | none => []
  | some e => e.signifiers.map (·.form)

/-- Honest accounting: (formal, prototype, primitive) entry counts. -/
def census (d : Dictionary) : Nat × Nat × Nat :=
  ( (d.entries.filter (·.defKind.isFormal)).length
  , (d.entries.filter (·.defKind == .prototype)).length
  , (d.entries.filter (·.defKind == .primitive)).length )

/-! ## § 6  Relational layer — typed edges, the EXACT content of which
    vector analogies are the lossy statistical shadow. -/

structure Edge where
  rel : String
  src : String
  dst : String
  evidence : SemEvidence := .proved
  /-- Provenance note: source document for proved edges; source MODEL for
      distributional ones. -/
  note : String := ""
deriving Repr, BEq, DecidableEq, Inhabited

def provedEdges (es : List Edge) : List Edge :=
  es.filter (·.evidence == .proved)

/-- One-step relational composition over PROVED edges only. Distributional
    edges are invisible to derivation BY CONSTRUCTION; the no-contamination
    theorem then makes that a kernel-checked fact about the pilot data. -/
def compose (es : List Edge) : List Edge :=
  let ps := provedEdges es
  ps.flatMap fun e1 =>
    (ps.filter fun e2 => e2.src == e1.dst).map fun e2 =>
      { rel := e1.rel ++ "∘" ++ e2.rel, src := e1.src, dst := e2.dst,
        evidence := .proved, note := "derived" }

/-- Everything the knowledge base asserts or derives (proved facts only). -/
def derivable (es : List Edge) : List Edge :=
  provedEdges es ++ compose es

/-! ## § 7  Vector-analogy conjectures and the verifier. -/

/-- A word2vec-style conjecture: a - b + c ≈ d. Carried as data with model
    provenance. Its exact content, when true, is a typed relation: some rel
    maps b ↦ a and c ↦ d, and the embedding parallelogram is that relation's
    statistical shadow. -/
structure Analogy where
  a : String
  b : String
  c : String
  d : String
  sourceModel : String := ""
deriving Repr, BEq, DecidableEq, Inhabited

/-- The promotion gate: a conjecture is verified iff a SINGLE proved relation
    maps b to a and c to d. Generator (embedding geometry) proposes;
    verifier (typed edges) disposes. -/
def Analogy.verified (an : Analogy) (es : List Edge) : Bool :=
  (provedEdges es).any fun e1 =>
    e1.src == an.b && e1.dst == an.a &&
      (provedEdges es).any fun e2 =>
        e2.rel == e1.rel && e2.src == an.c && e2.dst == an.d

end Formalisers.LeanLex
