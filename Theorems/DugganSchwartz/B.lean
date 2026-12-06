import Mathlib

/-!
# Duggan–Schwartz theorem: statement B (Gauss)

Source (issue #1, corrected 2026-12-06): Endriss, COMSOC slides 11–14, following Taylor (2002):
"Any voting rule for m ⩾ 3 alternatives that is nonimposed and immune to manipulation by both
optimistic and pessimistic voters must be weakly dictatorial."

Elementary phrasing. A ballot is a *rank map*: voter `i` gives every candidate a distinct
position `0, 1, …, |A| - 1`, where `0` is the top choice and a smaller number means "preferred".
That is a bijection `A ≃ Fin |A|`, i.e. a strict ranking of all candidates with no ties.

## Source quote → Lean, one line each
* "m ⩾ 3 alternatives"                         → `A` a finite type with `3 ≤ Fintype.card A`
* voters `i ∈ N`                                → `N` a finite, nonempty type
* profile `R ∈ L(A)ⁿ`                           → `P : N → Ballot A`, `Ballot A := A ≃ Fin (card A)`
* "irresolute voting rule F : L(A)ⁿ → 2^A \ {∅}" → `F : (N → Ballot A) → Set A`, `(F P).Nonempty`
* "nonimposed … every alternative x … a profile R under which x is the unique winner:
  F(R) = {x}"                                   → `NonImposed F`: `∀ x, ∃ P, F P = {x}`
* "optimist … prefers X over Y whenever she prefers her favourite x ∈ X over her favourite
  y ∈ Y"; "immune … if no optimistic voter can ever benefit from voting untruthfully"
                                                → `¬ OptimistCanGain F`. A gain for voter `i`
                                                  (true ballot `P i`, lie `P' i`, others fixed)
                                                  means some `x ∈ F P'` ranks above every
                                                  `y ∈ F P`, i.e. her favourite in `F P'` beats
                                                  her favourite in `F P`
* "pessimist … her least preferred x ∈ X over her least preferred y ∈ Y"; "immune …"
                                                → `¬ PessimistCanGain F`: no `x ∈ F P` that
                                                  ranks below every `y ∈ F P'`, i.e. her worst
                                                  in `F P'` never beats her worst in `F P`
* "weak dictator if top(Rᵢ) ∈ F(R) for every profile R"; "weakly dictatorial if it has (at
  least) a weak dictator"                       → `WeaklyDictatorial F`:
                                                  `∃ i, ∀ P a, P i a = 0 → a ∈ F P`
* "must be"                                     → the implication in `Statement`

Ranks in the gain conditions are always read off voter `i`'s *true* ballot `P i`.
-/

namespace TuriMath.DugganSchwartz.B

/-- A strict ballot: the rank position of each candidate, `0` = top choice. -/
abbrev Ballot (A : Type) [Fintype A] : Type := A ≃ Fin (Fintype.card A)

variable {A N : Type} [Fintype A]

/-- Nonimposed: every candidate is the sole winner at some profile. -/
def NonImposed (F : (N → Ballot A) → Set A) : Prop :=
  ∀ x : A, ∃ P : N → Ballot A, F P = {x}

/-- An optimistic voter `i` can gain: switching from the honest ballot `P i` to `P' i` (others
unchanged) makes some winner ranked (by `P i`) strictly above every honest winner. -/
def OptimistCanGain (F : (N → Ballot A) → Set A) : Prop :=
  ∃ (P P' : N → Ballot A) (i : N), (∀ j, j ≠ i → P' j = P j) ∧
    ∃ x ∈ F P', ∀ y ∈ F P, P i x < P i y

/-- A pessimistic voter `i` can gain: switching from `P i` to `P' i` (others unchanged), some
honest winner is ranked (by `P i`) strictly below every new winner. -/
def PessimistCanGain (F : (N → Ballot A) → Set A) : Prop :=
  ∃ (P P' : N → Ballot A) (i : N), (∀ j, j ≠ i → P' j = P j) ∧
    ∃ x ∈ F P, ∀ y ∈ F P', P i y < P i x

/-- Some voter's top choice (rank `0`) is always among the winners. -/
def WeaklyDictatorial (F : (N → Ballot A) → Set A) : Prop :=
  ∃ i : N, ∀ (P : N → Ballot A) (a : A), (P i a : ℕ) = 0 → a ∈ F P

/-- **Duggan–Schwartz.** With at least three candidates, a voting rule with nonempty winner sets
that is nonimposed and that neither an optimistic nor a pessimistic voter can manipulate is
weakly dictatorial. -/
def Statement : Prop :=
  ∀ (A N : Type) [Fintype A] [Fintype N], 3 ≤ Fintype.card A → Nonempty N →
    ∀ F : (N → Ballot A) → Set A, (∀ P, (F P).Nonempty) →
      NonImposed F → ¬ OptimistCanGain F → ¬ PessimistCanGain F → WeaklyDictatorial F

/-! ## Sanity section -/

/-- Turn a permutation of `Fin 3` into a ballot on `Fin 3` (`e a` is the rank of `a`). -/
def ballot3 (e : Equiv.Perm (Fin 3)) : Ballot (Fin 3) :=
  e.trans (finCongr (Fintype.card_fin 3).symm)

/-- Dictatorship of voter 0: the winner is voter 0's top choice. -/
def dict : (Fin 2 → Ballot (Fin 3)) → Set (Fin 3) := fun P => {a | (P 0 a : ℕ) = 0}

lemma dict_eq (P : Fin 2 → Ballot (Fin 3)) : dict P = {(P 0).symm ⟨0, by simp⟩} := by
  ext a
  simp only [dict, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h; rw [Equiv.eq_symm_apply]; exact Fin.ext h
  · rintro rfl; simp

/-- All hypotheses hold together: 3 candidates, 2 voters, and the dictatorship of voter 0 has
nonempty winner sets, is nonimposed, and neither kind of voter can manipulate it. -/
example : 3 ≤ Fintype.card (Fin 3) ∧ Nonempty (Fin 2) ∧ (∀ P, (dict P).Nonempty) ∧
    NonImposed dict ∧ ¬ OptimistCanGain dict ∧ ¬ PessimistCanGain dict := by
  refine ⟨by simp, ⟨0⟩, fun P => by simp [dict_eq], ?_, ?_, ?_⟩
  · intro x
    refine ⟨fun _ => ballot3 (Equiv.swap 0 x), ?_⟩
    rw [dict_eq]; congr 1
  · rintro ⟨P, P', i, hP, x, hx, hlt⟩
    rw [dict_eq] at hx
    by_cases hi : i = 0
    · subst hi
      have := hlt _ (by rw [dict_eq]; rfl)
      simp at this
    · have h0 : P' 0 = P 0 := hP 0 (Ne.symm hi)
      have := hlt x (by rw [dict_eq, ← h0]; exact hx)
      exact lt_irrefl _ this
  · rintro ⟨P, P', i, hP, x, hx, hlt⟩
    by_cases hi : i = 0
    · subst hi
      rw [dict_eq, Set.mem_singleton_iff] at hx
      subst hx
      have := hlt ((P' 0).symm ⟨0, by simp⟩) (by rw [dict_eq]; rfl)
      simp at this
    · have h0 : P' 0 = P 0 := hP 0 (Ne.symm hi)
      have := hlt x (by rw [dict_eq, h0]; rw [dict_eq] at hx; exact hx)
      exact lt_irrefl _ this

/-- …and its weak dictator is voter 0, so the conclusion holds there (as it must). -/
example : WeaklyDictatorial dict := ⟨0, fun _ _ h => h⟩

/-! ### Concrete checks -/

/-- "Everyone wins" is imposed: candidate 0 is never the *sole* winner (it is always one of
three). This is exactly the gap Gödel found in the first quote. -/
example : ¬ NonImposed (fun _ => Set.univ : (Fin 2 → Ballot (Fin 3)) → Set (Fin 3)) := by
  intro h
  obtain ⟨P, hP⟩ := h 0
  have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hP ▸ Set.mem_univ 1
  simp at this

/-- The constant rule "candidate 0 always wins" is imposed: candidate 1 is never the winner. -/
example : ¬ NonImposed (fun _ => {0} : (Fin 2 → Ballot (Fin 3)) → Set (Fin 3)) := by
  intro h
  obtain ⟨P, hP⟩ := h 1
  have := congrArg (fun s : Set (Fin 3) => (1 : Fin 3) ∈ s) hP
  simp at this

/-- With one voter, "elect the candidate you rank last" can be manipulated by an optimist:
honest `0 > 1 > 2` elects `2`; voting `0 > 2 > 1` elects `1`, which she ranks higher (1 < 2). -/
example : OptimistCanGain
    (fun P => {a | (P 0 a : ℕ) = 2} : (Fin 1 → Ballot (Fin 3)) → Set (Fin 3)) := by
  refine ⟨fun _ => ballot3 1, fun _ => ballot3 (Equiv.swap 1 2), 0,
    fun j hj => (hj (Subsingleton.elim j 0)).elim, 1, ?_, ?_⟩
  · simp [ballot3, Equiv.swap_apply_def]
  · intro y hy
    fin_cases y <;> simp_all [ballot3, Fin.lt_def]

/-- …and by a pessimist: in the same switch her worst honest winner `2` is replaced by `1`. -/
example : PessimistCanGain
    (fun P => {a | (P 0 a : ℕ) = 2} : (Fin 1 → Ballot (Fin 3)) → Set (Fin 3)) := by
  refine ⟨fun _ => ballot3 1, fun _ => ballot3 (Equiv.swap 1 2), 0,
    fun j hj => (hj (Subsingleton.elim j 0)).elim, 2, ?_, ?_⟩
  · simp [ballot3]
  · intro y hy
    fin_cases y <;> simp_all [ballot3, Fin.lt_def, Equiv.swap_apply_def]

end TuriMath.DugganSchwartz.B
