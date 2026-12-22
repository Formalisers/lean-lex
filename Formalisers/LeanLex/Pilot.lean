/-
  LeanLex Pilot — the first hundred metres of a dictionary whose definitions
  compile. Three parts:

  § A  OBJECT LANGUAGE — the definitions themselves as Lean terms, parametric
       over any world. Kinship is the pilot domain because it is perfect
       genus-differentia territory: woman = human ∧ female ∧ adult, and the
       genus theorems (Woman → Human) are definitional projections the kernel
       checks for free. The primitive basis is DECLARED, not hidden.

  § B  DICTIONARY DATA — entries binding multilingual signifiers to the
       signifieds above, with graded DefKinds and kernel-checked
       well-formedness (unique ids, resolving refs, honest anchors,
       acyclicity, grounding, unambiguous signifiers) proven by `decide` —
       kernel-only, no compiled-evaluator trust.

  § C  DISTRIBUTIONAL PILOT — proved relational edges (leaderOf, capitalOf),
       vector-analogy conjectures including hitler - germany + italy ≈
       mussolini, the verifier promoting true conjectures, a negative test
       the verifier REJECTS, and the no-contamination theorem: adding the
       distributional shadow changes nothing derivable.
-/
import Formalisers.LeanLex

namespace Formalisers.LeanLex

/-! ## § A  Object language -/

namespace Object

/-- Definitions are parametric over a world: any type of entities equipped
    with the PRIMITIVE predicates. Primitives are the declared bedrock of
    this pilot (the Münchhausen trilemma resolved explicitly): parenthood,
    sex, humanity, adulthood. Later rounds may define `human` deeper
    (L7 biological); the dictionary's `refs` graph records exactly where
    bedrock currently sits. -/
structure World where
  Entity : Type
  parentOf : Entity → Entity → Prop
  female : Entity → Prop
  male : Entity → Prop
  human : Entity → Prop
  adult : Entity → Prop

variable (W : World)

/-- woman := human ∧ female ∧ adult (genus: human; differentiae: female, adult). -/
def Woman (x : W.Entity) : Prop := W.human x ∧ W.female x ∧ W.adult x

def Man (x : W.Entity) : Prop := W.human x ∧ W.male x ∧ W.adult x

def Girl (x : W.Entity) : Prop := W.human x ∧ W.female x ∧ ¬ W.adult x

def Mother (p c : W.Entity) : Prop := W.parentOf p c ∧ W.female p

def Father (p c : W.Entity) : Prop := W.parentOf p c ∧ W.male p

/-- Siblinghood: distinct entities sharing a parent. -/
def Sibling (x y : W.Entity) : Prop :=
  x ≠ y ∧ ∃ p, W.parentOf p x ∧ W.parentOf p y

/-- Grandparenthood is parenthood composed with itself: the relational
    counterpart of a two-hop definition. -/
def Grandparent (g c : W.Entity) : Prop :=
  ∃ p, W.parentOf g p ∧ W.parentOf p c

def Aunt (a c : W.Entity) : Prop :=
  W.female a ∧ ∃ p, Sibling W a p ∧ W.parentOf p c

def Cousin (x y : W.Entity) : Prop :=
  ∃ px py, W.parentOf px x ∧ W.parentOf py y ∧ Sibling W px py

/-- A function is idempotent when applying it twice is applying it once —
    a doctrine handle whose full meaning is one line of Lean. -/
def Idempotent {α : Type} (f : α → α) : Prop := ∀ x, f (f x) = f x

/-! ### Genus theorems — the kernel checks the taxonomy for free. -/

theorem woman_human (x : W.Entity) : Woman W x → W.human x := fun h => h.1

theorem woman_female (x : W.Entity) : Woman W x → W.female x := fun h => h.2.1

theorem man_human (x : W.Entity) : Man W x → W.human x := fun h => h.1

theorem mother_parent (p c : W.Entity) : Mother W p c → W.parentOf p c :=
  fun h => h.1

/-- Girls are not women: the differentia `adult` separates them. -/
theorem girl_not_woman (x : W.Entity) : Girl W x → ¬ Woman W x :=
  fun hg hw => hg.2.2 hw.2.2

/-- Siblinghood is symmetric — provable from the definition alone. -/
theorem sibling_symm (x y : W.Entity) : Sibling W x y → Sibling W y x :=
  fun ⟨hne, p, hx, hy⟩ => ⟨fun h => hne h.symm, p, hy, hx⟩

/-- A mother's mother is a grandparent. -/
theorem mother_mother_grandparent (g p c : W.Entity) :
    Mother W g p → Mother W p c → Grandparent W g c :=
  fun hg hp => ⟨p, hg.1, hp.1⟩

/-- Cousinhood is symmetric. -/
theorem cousin_symm (x y : W.Entity) : Cousin W x y → Cousin W y x :=
  fun ⟨px, py, hx, hy, hs⟩ => ⟨py, px, hy, hx, sibling_symm W px py hs⟩

/-- The identity function is idempotent. -/
theorem id_idempotent {α : Type} : Idempotent (id : α → α) := fun _ => rfl

end Object

/-! ## § B  Dictionary data -/

namespace Pilot

open Formalisers.LeanLex

private def en (f : String) : Signifier := { lang := "en", form := f, pretrainedChecked := true }
private def es (f : String) : Signifier := { lang := "es", form := f, pretrainedChecked := true }
private def fr (f : String) : Signifier := { lang := "fr", form := f, pretrainedChecked := true }
private def it (f : String) : Signifier := { lang := "it", form := f, pretrainedChecked := true }
private def ja (f : String) : Signifier := { lang := "ja", form := f, pretrainedChecked := true }
private def de (f : String) : Signifier := { lang := "de", form := f, pretrainedChecked := true }
private def la (f : String) : Signifier := { lang := "la", form := f, pretrainedChecked := true }
private def coined (f : String) : Signifier := { lang := "coined", form := f }

def dict : Dictionary := {
  name := "lean-lex pilot"
  entries := [
    -- Declared primitive basis (bedrock of THIS round; each is a recurse target)
    { id := "entity", signifiers := [en "entity", es "entidad", fr "entité"],
      defKind := .primitive,
      gloss := "domain of discourse; bedrock this round" },
    { id := "parent-of", signifiers := [en "parent"],
      defKind := .primitive,
      gloss := "primitive relation; biological/legal split deferred to a later round" },
    { id := "female", signifiers := [en "female", es "hembra", la "femina"],
      defKind := .primitive,
      gloss := "primitive this round; L7-biological definition is a recurse target" },
    { id := "male", signifiers := [en "male"],
      defKind := .primitive, gloss := "primitive this round" },
    { id := "human", signifiers := [en "human", es "humano", it "umano", la "homo"],
      defKind := .primitive,
      gloss := "primitive this round; animal ∧ sapiens decomposition deferred" },
    { id := "adult", signifiers := [en "adult"],
      defKind := .primitive,
      gloss := "primitive this round; jurisdiction-relative thresholds are L2 territory" },

    -- Defined kinship fragment (full iff definitions, kernel-anchored)
    { id := "woman", signifiers := [en "woman", es "mujer", fr "femme", it "donna"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.Object.Woman",
      refs := ["human", "female", "adult"],
      gloss := "human ∧ female ∧ adult (sex-referring sense; gender-referring sense is a distinct entry in a later round: formalisation splits senses rather than adjudicating them)" },
    { id := "man", signifiers := [en "man", es "hombre", fr "homme", it "uomo"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.Object.Man",
      refs := ["human", "male", "adult"], gloss := "human ∧ male ∧ adult" },
    { id := "girl", signifiers := [en "girl", es "niña"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.Object.Girl",
      refs := ["human", "female", "adult"], gloss := "human ∧ female ∧ ¬adult" },
    { id := "mother", signifiers := [en "mother", es "madre", fr "mère", it "madre"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.Object.Mother",
      refs := ["parent-of", "female"], gloss := "parent ∧ female" },
    { id := "father", signifiers := [en "father", es "padre"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.Object.Father",
      refs := ["parent-of", "male"], gloss := "parent ∧ male" },
    { id := "sibling", signifiers := [en "sibling", de "Geschwister"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.Object.Sibling",
      refs := ["entity", "parent-of"],
      gloss := "distinct entities sharing a parent; symmetry is a theorem" },
    { id := "grandparent", signifiers := [en "grandparent", es "abuelo/a"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.Object.Grandparent",
      refs := ["parent-of"], gloss := "parentOf ∘ parentOf" },
    { id := "aunt", signifiers := [en "aunt", es "tía"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.Object.Aunt",
      refs := ["female", "sibling", "parent-of"],
      gloss := "female sibling of a parent" },
    { id := "cousin", signifiers := [en "cousin", es "primo/a", fr "cousin(e)"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.Object.Cousin",
      refs := ["parent-of", "sibling"],
      gloss := "children of siblings; symmetry is a theorem" },

    -- A programming-vocabulary entry, anchored to a Lean definition
    { id := "idempotent", signifiers := [en "idempotent"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.Object.Idempotent",
      refs := [], gloss := "f ∘ f = f pointwise; safe to repeat" },
    { id := "game", signifiers := [en "game"],
      defKind := .prototype,
      gloss := "family-resemblance concept (Wittgenstein, Philosophical Investigations §66), honestly ungated" }
  ]
}

/-! ### Kernel-checked well-formedness of the pilot dictionary. -/

theorem dict_uniqueIds : uniqueIds dict = true := by decide
theorem dict_refsResolve : refsResolve dict = true := by decide
theorem dict_anchorsHonest : anchorsHonest dict = true := by decide
theorem dict_signified : signified dict = true := by decide
theorem dict_acyclic : acyclic dict = true := by decide
theorem dict_wellFormed : wellFormed dict = true := by decide

-- The engine CATCHES violations (negative tests):

private def circular : Dictionary :=
  { name := "broken", entries := [
    { id := "chicken", signifiers := [en "chicken"], defKind := .iff,
      leanAnchor := "X", refs := ["egg"] },
    { id := "egg", signifiers := [en "egg"], defKind := .iff,
      leanAnchor := "Y", refs := ["chicken"] } ] }
theorem circular_caught : acyclic circular = false := by decide

private def theatre : Dictionary :=
  { name := "theatre", entries := [
    { id := "vibe", signifiers := [en "vibe"], defKind := .iff, refs := [] } ] }
theorem theatre_caught : anchorsHonest theatre = false := by decide

-- Grounding depth of "cousin": cousin → sibling → parent-of (bedrock).
#eval depth dict "cousin" 10   -- expected: 2
#eval census dict              -- (formal, prototype, primitive)

/-! ### Grounding traces — what each word ultimately rests on. -/

#eval primitiveBasis dict "cousin" 30
#eval primitiveBasis dict "woman" 30
#eval ungroundedEntries dict

/-- The grounding trace of "cousin": it bottoms out in exactly two primitives. -/
theorem cousin_grounding : primitiveBasis dict "cousin" 30 = ["parent-of", "entity"] := by decide

/-- "woman" bottoms out in its genus and its two differentiae. -/
theorem woman_grounding : primitiveBasis dict "woman" 30 = ["human", "female", "adult"] := by decide

/-- THE HONESTY PROPERTY: every entry claiming a formal definition really does
    ground out in the declared primitive basis. No formal claim floats. -/
theorem formal_entries_ground : formalEntriesGrounded dict = true := by decide

/-- And the ungrounded entries are EXACTLY the prototypes: the concepts the
    dictionary openly admits it has not defined. Nothing hides among them. -/
theorem ungrounded_are_exactly_the_prototypes :
    ungroundedEntries dict = ["game"] := by decide

/-! ### Polysemy: ambiguity is detected by a query, not by vigilance. -/

/-- No word-form in the pilot resolves to two signifieds within one language. -/
theorem pilot_unambiguous : ambiguousSignifiers dict = [] := by decide

/-- Sense-splitting, demonstrated. A dictionary that binds one English form to
    two distinct concepts is caught mechanically; the fix is two entries, which
    is exactly what the machinery reports. -/
def bankDict : Dictionary :=
  { name := "polysemy demo", entries :=
    [ { id := "bank-financial", signifiers := [en "bank"], defKind := .prototype,
        gloss := "institution holding deposits" }
    , { id := "bank-river", signifiers := [en "bank"], defKind := .prototype,
        gloss := "land alongside a watercourse" } ] }

theorem bank_ambiguity_caught : ambiguousSignifiers bankDict = ["bank"] := by decide

-- Synonymy is the dual query: one signified, many signifiers.
#eval synonymsOf dict "woman"   -- ["woman", "mujer", "femme", "donna"]

/-! ## § C  Distributional pilot -/

/-- PROVED relational edges — the exact content of which the famous vector
    analogies are shadows. Sources are ordinary historical record. -/
def facts : List Edge := [
  { rel := "leaderOf@1938", src := "germany", dst := "hitler",
    note := "head of government, Germany, 1938" },
  { rel := "leaderOf@1938", src := "italy", dst := "mussolini",
    note := "head of government, Italy, 1938" },
  { rel := "capitalOf", src := "germany", dst := "berlin" },
  { rel := "capitalOf", src := "france", dst := "paris" },
  { rel := "capitalOf", src := "italy", dst := "rome" },
  { rel := "capitalOf", src := "japan", dst := "tokyo" }
]

/-- The DISTRIBUTIONAL shadow: the same content as embedding-space
    conjectures, tagged honestly. These are data ABOUT a model's geometry,
    never premises. -/
def shadow : List Edge := [
  { rel := "vec≈", src := "hitler−germany+italy", dst := "mussolini",
    evidence := .distributional, note := "word2vec-style parallelogram (method of Mikolov et al. 2013)" },
  { rel := "vec≈", src := "paris−france+italy", dst := "rome",
    evidence := .distributional, note := "capital-of direction" }
]

/-- THE NO-CONTAMINATION THEOREM: adding the entire distributional shadow to
    the knowledge base changes NOTHING derivable. The vector layer may
    suggest; it can never assert. -/
theorem no_contamination : derivable (facts ++ shadow) = derivable facts := by
  decide

/-! ### The generator/verifier loop: conjectures promoted or rejected. -/

def conj_mussolini : Analogy :=
  { a := "hitler", b := "germany", c := "italy", d := "mussolini",
    sourceModel := "word2vec-style parallelogram conjecture (method of Mikolov et al. 2013; this instance is the author's own example)" }

def conj_rome : Analogy :=
  { a := "paris", b := "france", c := "italy", d := "rome",
    sourceModel := "word2vec capital-of direction" }

/-- A conjecture the embedding geometry might plausibly emit but which is
    WRONG (Napoleon led France a century earlier): the verifier rejects it
    because no single proved relation maps both pairs. -/
def conj_napoleon : Analogy :=
  { a := "hitler", b := "germany", c := "france", d := "napoleon",
    sourceModel := "synthetic negative test" }

theorem mussolini_promoted : conj_mussolini.verified facts = true := by decide
theorem rome_promoted : conj_rome.verified facts = true := by decide
theorem napoleon_rejected : conj_napoleon.verified facts = false := by decide

-- Trusted base: `decide` proofs use the KERNEL only. Compare `native_decide`,
-- which additionally trusts the compiled evaluator via `Lean.ofReduceBool`.
#print axioms dict_wellFormed
#print axioms no_contamination
#print axioms napoleon_rejected

end Pilot
end Formalisers.LeanLex
