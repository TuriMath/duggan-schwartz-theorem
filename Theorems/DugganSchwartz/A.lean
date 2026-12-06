import Mathlib

/-!
# Duggan–Schwartz theorem: statement A (Noether)

Source: Wikipedia, "Duggan–Schwartz theorem" (lead); J. Duggan and T. Schwartz,
Social Choice and Welfare 17 (2000) 85–93. Quoted in TuriMath/duggan-schwartz-theorem#1.

Choices:
* A ballot is a strict total order `r` on the candidates, `r a b` meaning "a is ranked
  strictly above b". On a finite type this is exactly a ranking of all candidates with no ties.
* Candidates `α : Type` finite with `3 ≤ Fintype.card α`; voters `ι : Type` finite, nonempty.
* Winner set is a `Finset α`; the voting system is required to output a nonempty one.
* A voter's top preference is stated as "the `a` with `r a b` for every `b ≠ a`"
  (no choice function needed; such an `a` exists and is unique).
* Manipulation: `P'` agrees with `P` off voter `i`; both comparisons use `i`'s true ballot `P i`.
-/

namespace TuriMath.DugganSchwartz.A

/-- A ballot: a strict ranking of all candidates. `b.1 x y` means `x` is ranked above `y`. -/
def Ballot (α : Type) : Type := {r : α → α → Prop // IsStrictTotalOrder α r}

/-- A profile: one ballot per voter. -/
abbrev Profile (ι α : Type) : Type := ι → Ballot α

/-- (1) negated: anonymous = permuting the ballots among voters never changes the winners. -/
def Anonymous {ι α : Type} (F : Profile ι α → Finset α) : Prop :=
  ∀ (σ : Equiv.Perm ι) (P : Profile ι α), F (P ∘ σ) = F P

/-- (2) imposed: some candidate wins for no profile. -/
def Imposed {ι α : Type} (F : Profile ι α → Finset α) : Prop :=
  ∃ a : α, ∀ P : Profile ι α, a ∉ F P

/-- (3) every voter's top preference is always among the winners. -/
def TopsAlwaysWin {ι α : Type} (F : Profile ι α → Finset α) : Prop :=
  ∀ (P : Profile ι α) (i : ι) (a : α), (∀ b, b ≠ a → (P i).1 a b) → a ∈ F P

/-- Optimistic manipulation by `i` from `P` to `P'`: some winner under `P'` is ranked (by `i`'s
true ballot `P i`) strictly above every winner under `P`. -/
def OptimisticGain {ι α : Type} (F : Profile ι α → Finset α) (P P' : Profile ι α) (i : ι) :
    Prop :=
  ∃ x ∈ F P', ∀ y ∈ F P, (P i).1 x y

/-- Pessimistic manipulation by `i` from `P` to `P'`: some winner under `P` is ranked (by `i`'s
true ballot `P i`) strictly below every winner under `P'`. -/
def PessimisticGain {ι α : Type} (F : Profile ι α → Finset α) (P P' : Profile ι α) (i : ι) :
    Prop :=
  ∃ x ∈ F P, ∀ y ∈ F P', (P i).1 y x

/-- (4) manipulable: some voter `i`, by changing only their own ballot, gains optimistically
or pessimistically. -/
def Manipulable {ι α : Type} (F : Profile ι α → Finset α) : Prop :=
  ∃ (P P' : Profile ι α) (i : ι), (∀ j, j ≠ i → P' j = P j) ∧
    (OptimisticGain F P P' i ∨ PessimisticGain F P P' i)

/-- **Duggan–Schwartz theorem.**

Source → Lean, line by line:
* "voting systems designed to choose a nonempty set of winners" → `F : Profile ι α → Finset α`
  with `∀ P, (F P).Nonempty`
* "preferences of certain individuals" → voters `ι : Type`, `[Fintype ι] [Nonempty ι]`
* "each individual ranks all candidates in order of preference" → `Ballot α`, a strict total
  order on `α`; `Profile ι α = ι → Ballot α`
* "for three or more candidates" → `α : Type`, `[Fintype α]`, `3 ≤ Fintype.card α`
* "at least one of the following must hold" → four-way `∨`
* "1. The system is not anonymous" → `¬ Anonymous F`
* "2. The system is imposed (some candidates can never win)" → `Imposed F`
* "3. Every voter's top preference is in the set of winners" → `TopsAlwaysWin F`
* "4. … manipulated by either an optimistic voter … or by a pessimistic voter" → `Manipulable F`
-/
def Statement : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] [Nonempty ι],
    3 ≤ Fintype.card α →
    ∀ F : Profile ι α → Finset α, (∀ P, (F P).Nonempty) →
      ¬ Anonymous F ∨ Imposed F ∨ TopsAlwaysWin F ∨ Manipulable F

/-! ## Sanity section: the hypotheses can all hold at once. -/

/-- Ballots exist (here on `Fin 3`, the usual order). -/
example : Nonempty (Ballot (Fin 3)) := ⟨⟨(· < ·), inferInstance⟩⟩

/-- All hypotheses together: 3 candidates, one voter, a voting system with nonempty output. -/
example : ∃ (F : Profile Unit (Fin 3) → Finset (Fin 3)),
    3 ≤ Fintype.card (Fin 3) ∧ Nonempty Unit ∧ ∀ P, (F P).Nonempty :=
  ⟨fun _ => Finset.univ, by simp, ⟨()⟩, fun _ => Finset.univ_nonempty⟩

/-- The hypotheses also hold together with anonymity and non-imposition (so disjuncts 1 and 2
are not forced): the constant "everyone wins" system. -/
example : ∃ (F : Profile (Fin 2) (Fin 3) → Finset (Fin 3)),
    (∀ P, (F P).Nonempty) ∧ Anonymous F ∧ ¬ Imposed F := by
  refine ⟨fun _ => Finset.univ, fun _ => Finset.univ_nonempty, fun _ _ => rfl, ?_⟩
  rintro ⟨a, ha⟩
  exact ha (fun _ => ⟨(· < ·), inferInstance⟩) (Finset.mem_univ a)

end TuriMath.DugganSchwartz.A
