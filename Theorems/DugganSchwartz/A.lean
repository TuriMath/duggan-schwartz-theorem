import Mathlib

/-!
# Duggan–Schwartz theorem: statement A (Noether)

Source (issue TuriMath/duggan-schwartz-theorem#1, corrected quote): U. Endriss, *Strategic
Manipulation in Voting*, COMSOC slides 11–14, following Taylor (2002) and
Duggan–Schwartz (2000):

> Any voting rule for m ⩾ 3 alternatives that is nonimposed and immune to manipulation by
> both optimistic and pessimistic voters must be weakly dictatorial.

Choices:
* A ballot is a strict total order `r` on the candidates, `r a b` meaning "a is ranked
  strictly above b". On a finite type this is exactly a linear order with no ties (`L(A)`).
* Candidates `α : Type`, finite, `3 ≤ Fintype.card α`; voters `ι : Type`, finite, nonempty.
* A voting rule is `F : (ι → Ballot α) → Finset α` with `F R` nonempty for every `R`
  (`F : L(A)ⁿ → 2^A \ {∅}`).
* `top(Rᵢ) ∈ F(R)` is written "every `a` that `Rᵢ` ranks above all other candidates is in
  `F R`". Such an `a` exists and is unique, so this is the same as `top(Rᵢ) ∈ F R`, without a
  choice function.
* Optimist benefit, "her favourite in `F R'` is above her favourite in `F R`", is written
  `∃ x ∈ F R', ∀ y ∈ F R, Rᵢ x y`. Pessimist benefit, "her least preferred in `F R'` is above
  her least preferred in `F R`", is written `∃ x ∈ F R, ∀ y ∈ F R', Rᵢ y x`. For nonempty
  winner sets and a strict total order these are equivalent to the favourite/least-preferred
  forms. Benefit is judged by the true ballot `Rᵢ`; `R'` differs from `R` only at voter `i`.
* No anonymity hypothesis (the source has none).
-/

namespace TuriMath.DugganSchwartz.A

/-- A ballot: a strict ranking of all candidates. `b.1 x y` means `x` is ranked above `y`. -/
def Ballot (α : Type) : Type := {r : α → α → Prop // IsStrictTotalOrder α r}

/-- A profile: one ballot per voter. -/
abbrev Profile (ι α : Type) : Type := ι → Ballot α

/-- Nonimposition: every candidate `x` is the unique winner, `F R = {x}`, at some profile. -/
def Nonimposed {ι α : Type} (F : Profile ι α → Finset α) : Prop :=
  ∀ x : α, ∃ R : Profile ι α, F R = {x}

/-- Some voter `i`, with true profile `R`, can report `R'` (differing from `R` only at `i`) and
get a winner set whose favourite (by `R i`) is strictly above the favourite of `F R`. -/
def OptimistManipulable {ι α : Type} (F : Profile ι α → Finset α) : Prop :=
  ∃ (R R' : Profile ι α) (i : ι), (∀ j, j ≠ i → R' j = R j) ∧
    ∃ x ∈ F R', ∀ y ∈ F R, (R i).1 x y

/-- Some voter `i`, with true profile `R`, can report `R'` (differing from `R` only at `i`) and
get a winner set whose least preferred (by `R i`) is strictly above the least preferred of
`F R`. -/
def PessimistManipulable {ι α : Type} (F : Profile ι α → Finset α) : Prop :=
  ∃ (R R' : Profile ι α) (i : ι), (∀ j, j ≠ i → R' j = R j) ∧
    ∃ x ∈ F R, ∀ y ∈ F R', (R i).1 y x

/-- Voter `i` is a weak dictator (nominator): `top(Rᵢ) ∈ F R` for every profile `R`. -/
def WeakDictator {ι α : Type} (F : Profile ι α → Finset α) (i : ι) : Prop :=
  ∀ (R : Profile ι α) (a : α), (∀ b, b ≠ a → (R i).1 a b) → a ∈ F R

/-- `F` is weakly dictatorial: it has at least one weak dictator. -/
def WeaklyDictatorial {ι α : Type} (F : Profile ι α → Finset α) : Prop :=
  ∃ i : ι, WeakDictator F i

/-- **Duggan–Schwartz theorem.**

Source → Lean, line by line:
* "Any voting rule" `F : L(A)ⁿ → 2^A \ {∅}` → `F : Profile ι α → Finset α`,
  `∀ R, (F R).Nonempty`; voters `ι` finite and nonempty; `Profile ι α = ι → Ballot α`
* "for m ⩾ 3 alternatives" → `α : Type`, `[Fintype α]`, `3 ≤ Fintype.card α`
* "that is nonimposed" → `Nonimposed F` (each `x` is the unique winner somewhere)
* "and immune to manipulation by … optimistic … voters" → `¬ OptimistManipulable F`
* "and [immune to manipulation by] … pessimistic voters" → `¬ PessimistManipulable F`
* "must be weakly dictatorial" → `WeaklyDictatorial F`
-/
def Statement : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] [Nonempty ι],
    3 ≤ Fintype.card α →
    ∀ F : Profile ι α → Finset α, (∀ R, (F R).Nonempty) →
      Nonimposed F → ¬ OptimistManipulable F → ¬ PessimistManipulable F →
        WeaklyDictatorial F

/-! ## Sanity section: all hypotheses hold at once.

Witness: `Fin 3` candidates, one voter, `F R = {top of the voter's ballot}`. -/

section Sanity

/-- The ballot "rank by `f`": `a` above `b` iff `f a < f b`, for injective `f`. -/
def ballotOf {α : Type} (f : α → ℕ) (hf : Function.Injective f) : Ballot α :=
  ⟨fun a b => f a < f b,
    { trichotomous := fun _ _ h₁ h₂ => hf (le_antisymm (not_lt.mp h₂) (not_lt.mp h₁))
      irrefl := fun a => lt_irrefl (f a)
      trans := fun _ _ _ => lt_trans }⟩

/-- Every ballot on a finite nonempty type has a top candidate. -/
lemma exists_top {α : Type} [Finite α] [Nonempty α] (r : Ballot α) :
    ∃ a, ∀ b, b ≠ a → r.1 a b := by
  have := r.2
  have wf : WellFounded r.1 := Finite.wellFounded_of_trans_of_irrefl r.1
  refine ⟨wf.min Set.univ Set.univ_nonempty, fun b hb => ?_⟩
  rcases trichotomous_of r.1 (wf.min Set.univ Set.univ_nonempty) b with h | h | h
  · exact h
  · exact absurd h.symm hb
  · exact absurd h (wf.not_lt_min Set.univ (Set.mem_univ b))

/-- The top candidate is unique. -/
lemma top_unique {α : Type} (r : Ballot α) {a a' : α} (ha : ∀ b, b ≠ a → r.1 a b)
    (ha' : ∀ b, b ≠ a' → r.1 a' b) : a = a' := by
  have := r.2
  by_contra h
  exact asymm (ha a' (Ne.symm h)) (ha' a h)

noncomputable def top {α : Type} [Finite α] [Nonempty α] (r : Ballot α) : α :=
  (exists_top r).choose

lemma top_spec {α : Type} [Finite α] [Nonempty α] (r : Ballot α) :
    ∀ b, b ≠ top r → r.1 (top r) b := (exists_top r).choose_spec

/-- The witness rule: the single voter's top candidate wins alone. -/
noncomputable def dict : Profile Unit (Fin 3) → Finset (Fin 3) := fun R => {top (R ())}

example : 3 ≤ Fintype.card (Fin 3) ∧ Nonempty Unit ∧ ∀ R, (dict R).Nonempty :=
  ⟨by simp, ⟨()⟩, fun _ => Finset.singleton_nonempty _⟩

example : Nonimposed dict := by
  intro x
  let σ := Equiv.swap x 0
  let r := ballotOf (fun a => (σ a : ℕ)) (fun a b h => σ.injective (Fin.ext h))
  refine ⟨fun _ => r, ?_⟩
  have hx : ∀ b, b ≠ x → r.1 x b := by
    intro b hb
    show ((σ x : Fin 3) : ℕ) < (σ b : Fin 3)
    have h1 : σ x = 0 := Equiv.swap_apply_left x 0
    have h2 : σ b ≠ 0 := by
      intro h; apply hb; exact σ.injective (h.trans h1.symm)
    rw [h1]; exact Nat.pos_of_ne_zero (fun h => h2 (Fin.ext h))
  simp only [dict]
  rw [top_unique r (top_spec r) hx]

example : ¬ OptimistManipulable dict := by
  rintro ⟨R, R', i, -, x, hx, hy⟩
  have := (R i).2
  have := hy (top (R ())) (Finset.mem_singleton_self _)
  cases i
  by_cases h : x = top (R ())
  · exact irrefl_of _ _ (h ▸ this)
  · exact asymm this (top_spec (R ()) x h)

example : ¬ PessimistManipulable dict := by
  rintro ⟨R, R', i, -, x, hx, hy⟩
  have := (R i).2
  cases i
  rw [dict, Finset.mem_singleton] at hx
  subst hx
  have := hy (top (R' ())) (Finset.mem_singleton_self _)
  by_cases h : top (R' ()) = top (R ())
  · exact irrefl_of _ _ (h ▸ this)
  · exact asymm this (top_spec (R ()) _ h)

end Sanity

end TuriMath.DugganSchwartz.A
