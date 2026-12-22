/-
  BlogTerms: ten lean-lex entries harvested from a series of published
  essays on formal verification and AI agents.

  Each formal entry's Lean anchor below IS its definition; the gloss is
  courtesy. Every anchor is stdlib-only (Mathlib-free, like the rest of
  LeanLex), so a concept the essay states over the reals is anchored here on a
  discrete scale and the gloss says so; nothing is claimed beyond the anchor.

  Source essays (one per entry, by essay slug):
    evidence-kind           agentic-ai-and-the-verifiable-trace
    verifiable-trace        agentic-ai-and-the-verifiable-trace (prototype)
    vacuous-check           continuous-enforcement-continuous-verification
    alignment-margin        alignment-margin
    warrant-narrowing       a-summary-is-not-a-permission
    staleness-window        yesterdays-permission
    delegation-chain        who-proves-the-agent-is-yours
    segregation-of-duties   refactor-the-workflow-not-the-worker
    liveness-property       never-breaks-a-rule-never-finishes
    negotiation-protocol    from-fixed-functions-to-negotiation-protocols
-/
import Formalisers.LeanLex
import Formalisers.LeanLex.Pilot

namespace Formalisers.LeanLex.BlogTerms

/-! ## Anchors -/

/-- evidence-kind: every item of a compliance trace is exactly one of these. -/
inductive EvidenceKind
  | proved     -- machine-checked
  | attested   -- signed by a named human or trusted system, with scope
  | judgement  -- rests on a human judgement no check discharges
deriving Repr, BEq, DecidableEq, Inhabited

/-- The three kinds are exhaustive (the inductive has no other constructor). -/
theorem evidenceKind_exhaustive (k : EvidenceKind) :
    k = .proved ∨ k = .attested ∨ k = .judgement := by
  cases k <;> simp

/-- vacuous-check: a Boolean check that accepts every input. It cannot
    discriminate, so passing it is evidence of nothing. -/
def Vacuous {α : Type} (p : α → Bool) : Prop := ∀ x, p x = true

/-- A witnessed counter-model: an input the check rejects. -/
structure CounterModel {α : Type} (p : α → Bool) where
  x : α
  rejects : p x = false

/-- One witnessed rejection is enough to show a check is not vacuous. -/
theorem counterModel_not_vacuous {α : Type} (p : α → Bool) (w : CounterModel p) :
    ¬ Vacuous p := by
  intro h
  have := h w.x
  rw [w.rejects] at this
  exact Bool.false_ne_true this

/-- The constant-true check is vacuous ("True in disguise"). -/
theorem constTrue_vacuous {α : Type} : Vacuous (fun (_ : α) => true) := fun _ => rfl

/-- alignment-margin, on a discrete perturbation scale 0, 1, ..., bound:
    the number of consecutive levels, from zero, at which every specified
    property still holds. The essay's real-valued supremum is the continuum
    version; this anchor does not claim it. -/
def alignmentMargin (holds : Nat → Bool) (bound : Nat) : Nat :=
  ((List.range (bound + 1)).takeWhile holds).length

/-- The margin never exceeds the scale it was measured on. -/
theorem alignmentMargin_le (holds : Nat → Bool) (bound : Nat) :
    alignmentMargin holds bound ≤ bound + 1 := by
  unfold alignmentMargin
  have h := (List.takeWhile_sublist (p := holds) (l := List.range (bound + 1))).length_le
  simpa using h

/-- A property that fails at level 2 has margin 2 (levels 0 and 1 hold). -/
example : alignmentMargin (fun d => d < 2) 10 = 2 := by decide

/-- A warrant: who may do which actions, from which tick until which tick. -/
structure Warrant where
  holder : String
  actions : List String
  validFrom : Nat
  validTo : Nat
deriving Repr, BEq, DecidableEq

def Warrant.permits (w : Warrant) (a : String) (t : Nat) : Bool :=
  w.actions.contains a && decide (w.validFrom ≤ t) && decide (t < w.validTo)

/-- warrant-narrowing: a summary `s` of an authoritative grant `w` is safe to
    act on only when it narrows `w`: same holder, no extra actions, and a
    validity window inside `w`'s. (A summary is not a permission.) -/
def Warrant.narrows (s w : Warrant) : Bool :=
  s.holder == w.holder && s.actions.all (w.actions.contains ·) &&
    decide (w.validFrom ≤ s.validFrom) && decide (s.validTo ≤ w.validTo)

/-- Soundness: whatever a narrowing summary permits, the grant permits. -/
theorem narrows_sound (s w : Warrant) (h : s.narrows w = true) (a : String) (t : Nat)
    (hp : s.permits a t = true) : w.permits a t = true := by
  simp only [Warrant.narrows, Warrant.permits, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h hp ⊢
  obtain ⟨⟨⟨_, hall⟩, hfrom⟩, hto⟩ := h
  obtain ⟨⟨hmem, hf⟩, ht⟩ := hp
  exact ⟨⟨hall a (List.contains_iff_mem.mp hmem), Nat.le_trans hfrom hf⟩,
    Nat.lt_of_lt_of_le ht hto⟩

/-- staleness-window: over a horizon of `H` ticks, the number of ticks on
    which an enforcement point's cached answer differs from the issuer's
    current answer. -/
def stalenessWindow (cached fresh : Nat → Bool) (H : Nat) : Nat :=
  ((List.range H).filter fun t => cached t != fresh t).length

/-- A cache that always agrees with the issuer has a zero window. -/
theorem stalenessWindow_self (f : Nat → Bool) (H : Nat) : stalenessWindow f f H = 0 := by
  simp [stalenessWindow]

/-- One link of a delegation chain: `issuer` hands `holder` a grant. -/
structure Link where
  issuer : String
  holder : String
  grant : List String
  depth : Nat
deriving Repr, BEq, DecidableEq

/-- delegation-chain (well-formed): each child is issued by its parent's
    holder, grants nothing its parent lacks, and has strictly less remaining
    depth. -/
def chainWellFormed : List Link → Bool
  | p :: c :: rest =>
      (c.issuer == p.holder && c.grant.all (p.grant.contains ·) && decide (c.depth < p.depth))
        && chainWellFormed (c :: rest)
  | _ => true

/-- Narrowing: in a well-formed chain every action any link grants is
    granted by the root. -/
theorem chain_narrowing : ∀ (root : Link) (rest : List Link),
    chainWellFormed (root :: rest) = true →
    ∀ l ∈ rest, ∀ a ∈ l.grant, a ∈ root.grant
  | _, [], _, l, hl, _, _ => by simp at hl
  | root, c :: rest, h, l, hl, a, ha => by
      simp only [chainWellFormed, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨⟨_, hsub⟩, _⟩, hrest⟩ := h
      have hc : ∀ x ∈ c.grant, x ∈ root.grant := fun x hx =>
        List.contains_iff_mem.mp (hsub x hx)
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hc a ha
      · exact hc a (chain_narrowing c rest hrest l hl' a ha)

/-- segregation-of-duties: the approvers of a workflow run are pairwise
    distinct and none is the claimant. -/
def segregated (claimant : String) (approvers : List String) : Bool :=
  decide approvers.Nodup && !approvers.contains claimant

example : segregated "ana" ["ben", "cy"] = true := by decide
example : segregated "ana" ["ben", "ana"] = false := by decide
example : segregated "ana" ["ben", "ben"] = false := by decide

/-- A run is an infinite sequence of events. -/
abbrev Run (E : Type) := Nat → E

def samePrefix {E : Type} (n : Nat) (σ τ : Run E) : Prop := ∀ i, i < n → σ i = τ i

/-- liveness-property (Alpern and Schneider): every finite prefix can be
    extended to a run that satisfies it ("something good eventually
    happens"). -/
def IsLiveness {E : Type} (P : Run E → Prop) : Prop :=
  ∀ (σ : Run E) (n : Nat), ∃ τ, samePrefix n σ τ ∧ P τ

/-- Its dual, safety: every violating run has a finite bad prefix. -/
def IsSafety {E : Type} (P : Run E → Prop) : Prop :=
  ∀ σ, ¬ P σ → ∃ n, ∀ τ, samePrefix n σ τ → ¬ P τ

/-- A prohibition: no event of the run is forbidden. -/
def Prohibits {E : Type} (forbid : E → Bool) (σ : Run E) : Prop := ∀ i, forbid (σ i) = false

/-- The essay's point: a rule set of prohibitions is satisfied by the run
    that does nothing, so prohibitions alone never make an agent finish. -/
theorem idle_satisfies_every_prohibition {E : Type} (forbid : E → Bool) (idle : E)
    (h : forbid idle = false) : Prohibits forbid (fun _ => idle) := fun _ => h

/-- Outcome of a negotiation: an agreement, or the declared fallback. -/
inductive Outcome (X : Type)
  | agreement (x : X)
  | fallback (x : X)
deriving Repr

/-- negotiation-protocol: from initial positions and rules, a bounded
    sequence of proposals reaches a terminal state that is an agreement or
    the fallback. Termination is by construction (at most `maxRounds`
    proposals are read). -/
structure NegotiationProtocol (S P X : Type) where
  step : S → P → S
  agreed : S → Option X
  fallback : S → X
  maxRounds : Nat

def NegotiationProtocol.run {S P X : Type} (np : NegotiationProtocol S P X)
    (init : S) (proposals : List P) : Outcome X :=
  let rec go : Nat → S → List P → Outcome X
    | _, s, [] => match np.agreed s with
        | some x => .agreement x
        | none => .fallback (np.fallback s)
    | 0, s, _ => match np.agreed s with
        | some x => .agreement x
        | none => .fallback (np.fallback s)
    | k + 1, s, p :: ps => match np.agreed s with
        | some x => .agreement x
        | none => go k (np.step s p) ps
  go np.maxRounds init proposals

/-! ## The dictionary -/

private def en (f : String) : Signifier := { lang := "en", form := f }

/-- Ten new entries plus the four primitives they rest on. -/
def dict : Dictionary := {
  name := "lean-lex/blog-terms"
  entries := [
    { id := "action", signifiers := [en "action"], defKind := .primitive,
      gloss := "something a principal may do, named by a string" },
    { id := "principal", signifiers := [en "principal", en "holder"], defKind := .primitive,
      gloss := "a person or agent identity that can hold a grant" },
    { id := "tick", signifiers := [en "tick"], defKind := .primitive,
      gloss := "a discrete moment in time" },
    { id := "check", signifiers := [en "check", en "predicate"], defKind := .primitive,
      gloss := "a Boolean function over inputs" },
    { id := "evidence-kind", signifiers := [en "evidence kind", en "proved / attested / judgement"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.BlogTerms.EvidenceKind", refs := ["check"],
      gloss := "every trace item is exactly one of proved, attested or judgement" },
    { id := "verifiable-trace", signifiers := [en "verifiable trace"], defKind := .prototype,
      refs := ["evidence-kind"],
      gloss := "evidence an autonomous system leaves about a decision; record, replay and certificate are distinct members" },
    { id := "vacuous-check", signifiers := [en "vacuous check", en "True in disguise"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.BlogTerms.Vacuous", refs := ["check"],
      gloss := "a check that accepts every input; a witnessed counter-model refutes it" },
    { id := "alignment-margin", signifiers := [en "alignment margin"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.BlogTerms.alignmentMargin", refs := ["check"],
      gloss := "consecutive perturbation levels from zero at which every property holds (discrete scale)" },
    { id := "warrant-narrowing", signifiers := [en "narrows", en "a summary is not a permission"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.BlogTerms.Warrant.narrows",
      refs := ["principal", "action", "tick"],
      gloss := "a summary may be acted on only if it narrows the authoritative grant" },
    { id := "staleness-window", signifiers := [en "staleness window"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.BlogTerms.stalenessWindow", refs := ["tick"],
      gloss := "ticks on which a cached permission differs from the issuer's current answer" },
    { id := "delegation-chain", signifiers := [en "well-formed delegation chain"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.BlogTerms.chainWellFormed",
      refs := ["principal", "action"],
      gloss := "each child issued by its parent's holder, attenuating its grant, with less depth" },
    { id := "segregation-of-duties", signifiers := [en "segregation of duties", en "separation of duties"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.BlogTerms.segregated", refs := ["principal"],
      gloss := "approvers pairwise distinct and none is the claimant" },
    { id := "liveness-property", signifiers := [en "liveness property"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.BlogTerms.IsLiveness", refs := ["tick"],
      gloss := "every finite prefix extends to a satisfying run; something good eventually happens" },
    { id := "negotiation-protocol", signifiers := [en "negotiation protocol"],
      defKind := .iff, leanAnchor := "Formalisers.LeanLex.BlogTerms.NegotiationProtocol", refs := ["principal"],
      gloss := "initial positions and rules, through bounded proposals, to agreement or fallback" }
  ]
}

theorem dict_wellFormed : wellFormed dict = true := by decide
theorem dict_formal_grounded : formalEntriesGrounded dict = true := by decide
theorem dict_unambiguous : ambiguousSignifiers dict = [] := by decide

/-- The new entries never duplicate a pilot concept id. -/
theorem disjoint_from_pilot :
    (dict.ids.all fun i => !(Formalisers.LeanLex.Pilot.dict.ids.contains i)) = true := by decide

/-- Honest census: 9 formal, 1 prototype, 4 primitives. -/
theorem dict_census : census dict = (9, 1, 4) := by decide

end Formalisers.LeanLex.BlogTerms
