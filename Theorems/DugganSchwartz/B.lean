import Mathlib

/-!
# Duggan–Schwartz theorem: statement B (Gauss)

Elementary phrasing. A ballot is a *rank map*: voter `i` gives every candidate a distinct
position `0, 1, …, |A| - 1`, where position `0` is the top choice and a smaller number means
"preferred". That is a bijection `A ≃ Fin |A|`, i.e. a strict ranking of all candidates with no
ties. The voting system returns a set of winners.

## Source quote → Lean, one line each
* "for three or more candidates"                → `3 ≤ Fintype.card A`, `A` a finite type
* "the preferences of certain individuals"     → a finite, nonempty type `N` of voters
* "each individual ranks all candidates"        → `Ballot A := A ≃ Fin (Fintype.card A)`
* "choose a nonempty set of winners"            → `F : (N → Ballot A) → Set A` with `(F P).Nonempty`
* "1. not anonymous"                            → `¬ Anonymous F`: permuting ballots among voters
                                                   (`P ∘ σ`) can change the winner set
* "2. imposed (some candidates can never win)"  → `Imposed F`: `∃ a, ∀ P, a ∉ F P`
* "3. every voter's top preference is in the set of winners"
                                                → `TopsAlwaysWin F`: whenever `P i a = 0`, `a ∈ F P`
* "4. manipulated by an optimistic voter … elect some candidate to a higher rank than all of
  those … elected if that voter had voted honestly"
                                                → `OptimisticManipulable F`: profiles `P`, `P'`
                                                   differing only at voter `i`, and
                                                   `x ∈ F P'` with `P i x < P i y` for all `y ∈ F P`
* "… or by a pessimistic voter … exclude some candidate to a lower rank than all of those
  candidates who were elected due that voter voting strategically"
                                                → `PessimisticManipulable F`: `x ∈ F P` with
                                                   `P i y < P i x` for all `y ∈ F P'`
* "at least one of the following must hold"     → the four-way (five-way, with the two kinds of
                                                   manipulation) disjunction in `Statement`

Ranks are judged by voter `i`'s *true* ballot `P i` (the honest profile is `P`, the strategic one
is `P'`).
-/

namespace TuriMath.DugganSchwartz.B

/-- A strict ballot: the rank position of each candidate, `0` = top choice. -/
abbrev Ballot (A : Type) [Fintype A] : Type := A ≃ Fin (Fintype.card A)

variable {A N : Type} [Fintype A]

/-- Anonymous: reshuffling the ballots among the voters never changes the winners. -/
def Anonymous (F : (N → Ballot A) → Set A) : Prop :=
  ∀ (P : N → Ballot A) (σ : Equiv.Perm N), F (fun j => P (σ j)) = F P

/-- Imposed: some candidate is a winner at no profile. -/
def Imposed (F : (N → Ballot A) → Set A) : Prop :=
  ∃ a : A, ∀ P : N → Ballot A, a ∉ F P

/-- At every profile, every voter's top choice (rank `0`) is among the winners. -/
def TopsAlwaysWin (F : (N → Ballot A) → Set A) : Prop :=
  ∀ (P : N → Ballot A) (i : N) (a : A), (P i a : ℕ) = 0 → a ∈ F P

/-- An optimistic voter `i` can gain: by switching from the honest ballot `P i` to `P' i`
(others unchanged), some new winner is ranked (by `P i`) strictly above every honest winner. -/
def OptimisticManipulable (F : (N → Ballot A) → Set A) : Prop :=
  ∃ (P P' : N → Ballot A) (i : N), (∀ j, j ≠ i → P' j = P j) ∧
    ∃ x ∈ F P', ∀ y ∈ F P, P i x < P i y

/-- A pessimistic voter `i` can gain: by switching from `P i` to `P' i` (others unchanged), some
honest winner is ranked (by `P i`) strictly below every new winner, so it is excluded. -/
def PessimisticManipulable (F : (N → Ballot A) → Set A) : Prop :=
  ∃ (P P' : N → Ballot A) (i : N), (∀ j, j ≠ i → P' j = P j) ∧
    ∃ x ∈ F P, ∀ y ∈ F P', P i y < P i x

/-- **Duggan–Schwartz.** With at least three candidates, every voting system choosing a nonempty
set of winners is not anonymous, or imposed, or always elects every voter's top choice, or is
manipulable by an optimistic or by a pessimistic voter. -/
def Statement : Prop :=
  ∀ (A N : Type) [Fintype A] [Fintype N], 3 ≤ Fintype.card A → Nonempty N →
    ∀ F : (N → Ballot A) → Set A, (∀ P, (F P).Nonempty) →
      ¬ Anonymous F ∨ Imposed F ∨ TopsAlwaysWin F ∨
        OptimisticManipulable F ∨ PessimisticManipulable F

/-! ## Sanity section -/

/-- Turn a permutation of `Fin 3` into a ballot on `Fin 3` (`e a` is the rank of `a`). -/
def ballot3 (e : Equiv.Perm (Fin 3)) : Ballot (Fin 3) :=
  e.trans (finCongr (Fintype.card_fin 3).symm)

/-- The hypotheses hold together: 3 candidates, 1 voter, "everyone wins" has nonempty output. -/
example : 3 ≤ Fintype.card (Fin 3) ∧ Nonempty (Fin 1) ∧
    ∀ P : Fin 1 → Ballot (Fin 3), ((fun _ => Set.univ : (Fin 1 → Ballot (Fin 3)) → Set (Fin 3)) P).Nonempty :=
  ⟨by simp, ⟨0⟩, fun _ => Set.univ_nonempty⟩

/-- Same with 2 voters (a nonempty voter set larger than one). -/
example : Nonempty (Fin 2) ∧ 3 ≤ Fintype.card (Fin 4) := ⟨⟨0⟩, by simp⟩

/-! ### Concrete checks -/

/-- "Everyone wins" is anonymous, not imposed, and elects every top choice (disjunct 3). -/
example : Anonymous (fun _ => Set.univ : (Fin 2 → Ballot (Fin 3)) → Set (Fin 3)) ∧
    ¬ Imposed (fun _ => Set.univ : (Fin 2 → Ballot (Fin 3)) → Set (Fin 3)) ∧
    TopsAlwaysWin (fun _ => Set.univ : (Fin 2 → Ballot (Fin 3)) → Set (Fin 3)) := by
  refine ⟨fun _ _ => rfl, ?_, fun _ _ _ _ => Set.mem_univ _⟩
  rintro ⟨a, ha⟩
  exact ha (fun _ => ballot3 1) (Set.mem_univ a)

/-- The constant system "candidate 0 always wins" is imposed: candidate 1 never wins. -/
example : Imposed (fun _ => {0} : (Fin 2 → Ballot (Fin 3)) → Set (Fin 3)) :=
  ⟨1, fun _ h => by simp at h⟩

/-- The dictatorship of voter 0 (winner = voter 0's top choice) is not anonymous with 2 voters:
voter 0 ranks 0 first and voter 1 ranks 1 first; swapping them changes the winner from 0 to 1. -/
example : ¬ Anonymous (fun P => {a | (P 0 a : ℕ) = 0} : (Fin 2 → Ballot (Fin 3)) → Set (Fin 3)) := by
  intro h
  have := h (fun j => if j = 0 then ballot3 1 else ballot3 (Equiv.swap 0 1)) (Equiv.swap 0 1)
  have h0 := congrArg (fun s : Set (Fin 3) => (0 : Fin 3) ∈ s) this
  simp [ballot3, Equiv.swap_apply_def] at h0

/-- With one voter, "elect the candidate you rank last" is optimistically manipulable:
the honest ballot `0 > 1 > 2` elects `2`; voting `0 > 2 > 1` instead elects `1`, which the
voter ranks above `2` (rank 1 < rank 2). -/
example : OptimisticManipulable
    (fun P => {a | (P 0 a : ℕ) = 2} : (Fin 1 → Ballot (Fin 3)) → Set (Fin 3)) := by
  refine ⟨fun _ => ballot3 1, fun _ => ballot3 (Equiv.swap 1 2), 0, fun j hj => (hj (Subsingleton.elim j 0)).elim,
    1, ?_, ?_⟩
  · simp [ballot3, Equiv.swap_apply_def]
  · intro y hy
    fin_cases y <;> simp_all [ballot3, Fin.lt_def]

/-- …and it is also pessimistically manipulable: in the same switch the honest winner `2` is
excluded, ranked below the new winner `1`. -/
example : PessimisticManipulable
    (fun P => {a | (P 0 a : ℕ) = 2} : (Fin 1 → Ballot (Fin 3)) → Set (Fin 3)) := by
  refine ⟨fun _ => ballot3 1, fun _ => ballot3 (Equiv.swap 1 2), 0, fun j hj => (hj (Subsingleton.elim j 0)).elim,
    2, ?_, ?_⟩
  · simp [ballot3]
  · intro y hy
    fin_cases y <;> simp_all [ballot3, Fin.lt_def, Equiv.swap_apply_def]

end TuriMath.DugganSchwartz.B
