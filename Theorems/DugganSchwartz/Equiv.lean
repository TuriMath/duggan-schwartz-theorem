import Mathlib
import Theorems.DugganSchwartz.A
import Theorems.DugganSchwartz.B

/-!
# Duggan–Schwartz: statements A and B are equivalent (Euler)

We build a bijection between A's ballots (strict total orders) and B's ballots (rank maps
`α ≃ Fin (card α)`), transport profiles along it, and match each hypothesis and the conclusion.
Neither statement is ever proved here: each direction takes the other statement as hypothesis.
-/

namespace TuriMath.DugganSchwartz.Equiv

open Classical

variable {α : Type} [Fintype α]

/-- rank of `x` under `b`: the number of candidates ranked above `x` (top = 0). -/
noncomputable def rk (b : A.Ballot α) (x : α) : Fin (Fintype.card α) :=
  ⟨(Finset.univ.filter fun y => b.1 y x).card, by
    have h := b.2
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hs => ?_⟩
    have := hs (Finset.mem_univ x)
    simp only [Finset.mem_filter] at this
    exact irrefl_of b.1 x this.2⟩

lemma rk_mono (b : A.Ballot α) {x y : α} (hxy : b.1 x y) : rk b x < rk b y := by
  have h := b.2
  show (Finset.univ.filter fun z => b.1 z x).card < (Finset.univ.filter fun z => b.1 z y).card
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact trans_of b.1 hz hxy
  · have := hs (Finset.mem_filter.2 ⟨Finset.mem_univ x, hxy⟩)
    simp only [Finset.mem_filter] at this
    exact irrefl_of b.1 x this.2

lemma rk_lt_iff (b : A.Ballot α) (x y : α) : rk b x < rk b y ↔ b.1 x y := by
  have h := b.2
  refine ⟨fun hlt => ?_, rk_mono b⟩
  rcases trichotomous_of b.1 x y with hxy | rfl | hyx
  · exact hxy
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (rk_mono b hyx) (not_lt_of_gt hlt)

lemma rk_injective (b : A.Ballot α) : Function.Injective (rk b) := by
  intro x y hxy
  have h := b.2
  rcases trichotomous_of b.1 x y with hxy' | rfl | hyx
  · exact absurd hxy (ne_of_lt (rk_mono b hxy'))
  · rfl
  · exact absurd hxy (ne_of_gt (rk_mono b hyx))

/-- A ballot to a rank map. -/
noncomputable def toB (b : A.Ballot α) : B.Ballot α :=
  Equiv.ofBijective (rk b) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨rk_injective b, by simp⟩)

/-- A rank map to a ballot. -/
def toA (e : B.Ballot α) : A.Ballot α :=
  ⟨fun x y => e x < e y, by
    refine { trichotomous := ?_, irrefl := ?_, trans := ?_ }
    · intro x y h1 h2
      exact e.injective (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
    · intro x; exact lt_irrefl _
    · intro x y z h1 h2; exact lt_trans h1 h2⟩

lemma toB_apply (b : A.Ballot α) (x : α) : toB b x = rk b x := rfl

lemma toA_rel (e : B.Ballot α) (x y : α) : (toA e).1 x y ↔ e x < e y := Iff.rfl

lemma toA_toB (b : A.Ballot α) : toA (toB b) = b := by
  apply Subtype.ext
  funext x y
  exact propext (rk_lt_iff b x y)

lemma toB_toA (e : B.Ballot α) : toB (toA e) = e := by
  apply Equiv.ext
  intro x
  apply Fin.ext
  rw [toB_apply]
  show (Finset.univ.filter fun y => (toA e).1 y x).card = (e x : ℕ)
  have : (Finset.univ.filter fun y => (toA e).1 y x).card
      = (Finset.univ.filter fun k : Fin (Fintype.card α) => k < e x).card := by
    apply Finset.card_equiv e
    intro y
    simp [toA_rel]
  rw [this]
  have h2 := Fin.card_filter_val_lt (n := Fintype.card α) (m := (e x : ℕ))
  simp only [Fin.lt_def] at *
  rw [show (e x : ℕ) = min (Fintype.card α) (e x) from (min_eq_right (e x).2.le).symm]
  simpa using h2

lemma rk_zero_iff (b : A.Ballot α) (a : α) :
    (toB b a : ℕ) = 0 ↔ ∀ c, c ≠ a → b.1 a c := by
  have h := b.2
  show (Finset.univ.filter fun y => b.1 y a).card = 0 ↔ _
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro H c hc
    rcases trichotomous_of b.1 a c with h1 | h1 | h1
    · exact h1
    · exact absurd h1.symm hc
    · exact absurd h1 (H (Finset.mem_univ c))
  · intro H c _ hca
    by_cases hc : c = a
    · subst hc; exact irrefl_of b.1 c hca
    · exact asymm_of b.1 (H c hc) hca


/-! ## Transport of profiles -/

section transport
variable {ι : Type}

/-- B-profile from an A-profile. -/
noncomputable def pB (P : ι → A.Ballot α) : ι → B.Ballot α := fun i => toB (P i)
/-- A-profile from a B-profile. -/
def pA (Q : ι → B.Ballot α) : ι → A.Ballot α := fun i => toA (Q i)

lemma pA_pB (P : ι → A.Ballot α) : pA (pB P) = P := funext fun i => toA_toB _
lemma pB_pA (Q : ι → B.Ballot α) : pB (pA Q) = Q := funext fun i => toB_toA _

end transport

theorem _root_.TuriMath.DugganSchwartz.equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA α ι _ _ h3 hι F hF hni hopt hpes
    classical
    -- the A-rule induced by `F`
    let FA : (ι → A.Ballot α) → Finset α := fun P => (F (pB P)).toFinset
    have memFA : ∀ P x, x ∈ FA P ↔ x ∈ F (pB P) := fun P x => by simp [FA]
    have hFA : ∀ P, (FA P).Nonempty := fun P => by
      obtain ⟨x, hx⟩ := hF (pB P)
      exact ⟨x, (memFA P x).2 hx⟩
    have hniA : A.Nonimposed FA := fun x => by
      obtain ⟨Q, hQ⟩ := hni x
      refine ⟨pA Q, ?_⟩
      ext y
      rw [memFA, pB_pA, hQ]
      simp
    have hoptA : ¬ A.OptimistManipulable FA := by
      rintro ⟨P, P', i, hag, x, hx, hxy⟩
      refine hopt ⟨pB P, pB P', i, fun j hj => by simp [pB, hag j hj], x, (memFA P' x).1 hx,
        fun y hy => (rk_lt_iff (P i) x y).2 (hxy y ((memFA P y).2 hy))⟩
    have hpesA : ¬ A.PessimistManipulable FA := by
      rintro ⟨P, P', i, hag, x, hx, hxy⟩
      refine hpes ⟨pB P, pB P', i, fun j hj => by simp [pB, hag j hj], x, (memFA P x).1 hx,
        fun y hy => (rk_lt_iff (P i) y x).2 (hxy y ((memFA P' y).2 hy))⟩
    obtain ⟨i, hi⟩ := @hA α ι _ _ hι h3 FA hFA hniA hoptA hpesA
    refine ⟨i, fun Q a h0 => ?_⟩
    have hQ : ∀ b, b ≠ a → (pA Q i).1 a b := by
      intro b hb
      show Q i a < Q i b
      have hne : Q i b ≠ Q i a := fun e => hb (Equiv.injective (Q i) e)
      have : (Q i b : ℕ) ≠ 0 := fun e => hne (Fin.ext (by omega))
      show (Q i a : ℕ) < Q i b
      omega
    have := (memFA _ a).1 (hi (pA Q) a hQ)
    rwa [pB_pA] at this
  · intro hB α ι _ _ hι h3 F hF hni hopt hpes
    classical
    let FB : (ι → B.Ballot α) → Set α := fun Q => ↑(F (pA Q))
    have memFB : ∀ Q x, x ∈ FB Q ↔ x ∈ F (pA Q) := fun Q x => Iff.rfl
    have hFB : ∀ Q, (FB Q).Nonempty := fun Q => by
      obtain ⟨x, hx⟩ := hF (pA Q)
      exact ⟨x, hx⟩
    have hniB : B.NonImposed FB := fun x => by
      obtain ⟨P, hP⟩ := hni x
      refine ⟨pB P, ?_⟩
      ext y
      rw [memFB, pA_pB, hP]
      simp
    have hoptB : ¬ B.OptimistCanGain FB := by
      rintro ⟨Q, Q', i, hag, x, hx, hxy⟩
      exact hopt ⟨pA Q, pA Q', i, fun j hj => by simp [pA, hag j hj], x, hx,
        fun y hy => hxy y hy⟩
    have hpesB : ¬ B.PessimistCanGain FB := by
      rintro ⟨Q, Q', i, hag, x, hx, hxy⟩
      exact hpes ⟨pA Q, pA Q', i, fun j hj => by simp [pA, hag j hj], x, hx,
        fun y hy => hxy y hy⟩
    obtain ⟨i, hi⟩ := @hB α ι _ _ h3 hι FB hFB hniB hoptB hpesB
    refine ⟨i, fun P a ha => ?_⟩
    have h0 : (pB P i a : ℕ) = 0 := (rk_zero_iff (P i) a).2 ha
    have := (memFB _ a).1 (hi (pB P) a h0)
    rwa [pA_pB] at this

end TuriMath.DugganSchwartz.Equiv
