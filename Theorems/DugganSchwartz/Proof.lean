import Mathlib
import Theorems.DugganSchwartz.A
import Theorems.DugganSchwartz.Equiv

/-!
# Duggan–Schwartz theorem: proof (Euler)

Plan (issue #1, turn-3 comment):
* elementary consequences of immunity to optimists and pessimists;
* on profiles where everyone ranks a pair `{x,y}` on top, the outcome depends only on who
  prefers `x` to `y` (`W`);
* removal / link lemmas on profiles with a triple on top give transitivity of the strict
  relation `x ≻ y ↔ W = {x}`;
* Gibbard's oligarchy argument gives a voter `d` with a veto on pairs;
* a witness-profile walk shows `d` is a weak dictator.
-/

namespace TuriMath.DugganSchwartz.Proof

open Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open TuriMath.DugganSchwartz.A

variable {α ι : Type} [Fintype α] [Fintype ι]

/-! ## Ballot basics -/

lemma b_irrefl (r : Ballot α) (x : α) : ¬ r.1 x x := by
  have := r.2; exact irrefl_of _ x

lemma b_asymm (r : Ballot α) {x y : α} (h : r.1 x y) : ¬ r.1 y x := by
  have := r.2; exact asymm_of _ h

lemma b_trans (r : Ballot α) {x y z : α} (h1 : r.1 x y) (h2 : r.1 y z) : r.1 x z := by
  have := r.2; exact trans_of _ h1 h2

lemma b_total (r : Ballot α) {x y : α} (h : x ≠ y) : r.1 x y ∨ r.1 y x := by
  have := r.2
  rcases trichotomous_of r.1 x y with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd h1 h
  · exact Or.inr h1

/-- A ballot from an injective key: smaller key = ranked higher. -/
def ofKey (k : α → ℕ) (hk : Function.Injective k) : Ballot α := ballotOf k hk

lemma ofKey_rel (k : α → ℕ) (hk : Function.Injective k) (x y : α) :
    (ofKey k hk).1 x y ↔ k x < k y := Iff.rfl

/-- base numbering of candidates -/
noncomputable def enc (p : α) : ℕ := (Fintype.equivFin α p : ℕ)

lemma enc_lt (p : α) : enc p < Fintype.card α := (Fintype.equivFin α p).2

lemma enc_inj {p q : α} (h : enc p = enc q) : p = q :=
  (Fintype.equivFin α).injective (Fin.ext h)

/-- `x` first, `y` second, then the rest. -/
noncomputable def key2 (x y : α) (p : α) : ℕ :=
  if p = x then 0 else if p = y then 1 else enc p + 2

lemma key2_inj (x y : α) : Function.Injective (key2 x y) := by
  intro p q h
  unfold key2 at h
  split_ifs at h <;> first | (subst_vars; rfl) | omega | exact enc_inj (by omega)

noncomputable def mk2 (x y : α) : Ballot α := ofKey (key2 x y) (key2_inj x y)

/-- `x`, `y`, `z` on top in this order, then the rest. -/
noncomputable def key3 (x y z : α) (p : α) : ℕ :=
  if p = x then 0 else if p = y then 1 else if p = z then 2 else enc p + 3

lemma key3_inj (x y z : α) : Function.Injective (key3 x y z) := by
  intro p q h
  unfold key3 at h
  split_ifs at h <;> first | (subst_vars; rfl) | omega | exact enc_inj (by omega)

noncomputable def mk3 (x y z : α) : Ballot α := ofKey (key3 x y z) (key3_inj x y z)

/-- `u` first, `t` last, the rest in between. -/
noncomputable def keyFL (u t : α) (p : α) : ℕ :=
  if p = u then 0 else if p = t then Fintype.card α + 1 else enc p + 1

lemma keyFL_inj (u t : α) : Function.Injective (keyFL u t) := by
  intro p q h
  unfold keyFL at h
  have := enc_lt p; have := enc_lt q
  split_ifs at h <;> first | (subst_vars; rfl) | omega | exact enc_inj (by omega)

noncomputable def mkFL (u t : α) : Ballot α := ofKey (keyFL u t) (keyFL_inj u t)

/-- Lift the set `B` to the top of `r`, keeping the order of `r` inside and outside `B`. -/
noncomputable def keyLift (r : Ballot α) (B : Finset α) (p : α) : ℕ :=
  if p ∈ B then (Equiv.rk r p : ℕ) else Fintype.card α + (Equiv.rk r p : ℕ)

lemma keyLift_inj (r : Ballot α) (B : Finset α) : Function.Injective (keyLift r B) := by
  intro p q h
  unfold keyLift at h
  have hp := (Equiv.rk r p).2; have hq := (Equiv.rk r q).2
  split_ifs at h
  · exact Equiv.rk_injective r (Fin.ext h)
  · omega
  · omega
  · exact Equiv.rk_injective r (Fin.ext (by omega))

noncomputable def lift (r : Ballot α) (B : Finset α) : Ballot α :=
  ofKey (keyLift r B) (keyLift_inj r B)

lemma lift_rel (r : Ballot α) (B : Finset α) (p q : α) :
    (lift r B).1 p q ↔ (p ∈ B ∧ q ∉ B) ∨ ((p ∈ B ↔ q ∈ B) ∧ r.1 p q) := by
  show keyLift r B p < keyLift r B q ↔ _
  have hp := (Equiv.rk r p).2; have hq := (Equiv.rk r q).2
  have key := Equiv.rk_lt_iff r p q
  rw [Fin.lt_def] at key
  unfold keyLift
  split_ifs with h1 h2 h2 <;> simp_all <;> omega


section rels
variable {x y z u t p q : α}

lemma mk2_rel : (mk2 x y).1 p q ↔ key2 x y p < key2 x y q := Iff.rfl
lemma mk3_rel : (mk3 x y z).1 p q ↔ key3 x y z p < key3 x y z q := Iff.rfl
lemma mkFL_rel : (mkFL u t).1 p q ↔ keyFL u t p < keyFL u t q := Iff.rfl

lemma mk2_first (hxy : x ≠ y) (hq : q ≠ x) : (mk2 x y).1 x q := by
  rw [mk2_rel]; unfold key2; split_ifs <;> simp_all

lemma mk2_second (hxy : x ≠ y) (hq1 : q ≠ x) (hq2 : q ≠ y) : (mk2 x y).1 y q := by
  rw [mk2_rel]; unfold key2; split_ifs <;> simp_all

lemma mk3_top (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hp : p = x ∨ p = y ∨ p = z)
    (hq : q ≠ x ∧ q ≠ y ∧ q ≠ z) : (mk3 x y z).1 p q := by
  rw [mk3_rel]; unfold key3
  rcases hp with rfl | rfl | rfl <;> split_ifs <;> simp_all

lemma mk3_xy (hxy : x ≠ y) : (mk3 x y z).1 x y := by
  rw [mk3_rel]; unfold key3; split_ifs <;> simp_all

lemma mk3_xz (hxy : x ≠ y) (hxz : x ≠ z) : (mk3 x y z).1 x z := by
  rw [mk3_rel]; unfold key3; split_ifs <;> simp_all

lemma mk3_yz (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : (mk3 x y z).1 y z := by
  rw [mk3_rel]; unfold key3; split_ifs <;> simp_all

lemma mkFL_first (hut : u ≠ t) (hq : q ≠ u) : (mkFL u t).1 u q := by
  rw [mkFL_rel]; unfold keyFL; split_ifs <;> simp_all

lemma mkFL_last (hut : u ≠ t) (hq : q ≠ t) : (mkFL u t).1 q t := by
  rw [mkFL_rel]; unfold keyFL; have := enc_lt q; split_ifs <;> simp_all

end rels

/-! ## Hybrid profiles: change voters one at a time -/

/-- voters in `s` use `R'`, the others `R`. -/
noncomputable def hyb (R R' : Profile ι α) (s : Finset ι) : Profile ι α :=
  fun j => if j ∈ s then R' j else R j

lemma hyb_insert (R R' : Profile ι α) (s : Finset ι) (a : ι) :
    hyb R R' (insert a s) = Function.update (hyb R R' s) a (R' a) := by
  funext j
  by_cases h : j = a
  · subst h; simp [hyb]
  · simp [hyb, h]

lemma hyb_cases (R R' : Profile ι α) (s : Finset ι) (j : ι) :
    hyb R R' s j = R j ∨ hyb R R' s j = R' j := by
  unfold hyb; split_ifs <;> simp

lemma walk (R R' : Profile ι α) (P : Profile ι α → Prop) (h0 : P R)
    (hstep : ∀ (s : Finset ι) (a : ι), a ∉ s → P (hyb R R' s) →
      P (Function.update (hyb R R' s) a (R' a))) : P R' := by
  have key : ∀ s : Finset ι, P (hyb R R' s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : hyb R R' ∅ = R := by funext j; simp [hyb]
      rw [this]; exact h0
    | insert a s ha ih => rw [hyb_insert]; exact hstep s a ha ih
  have : hyb R R' Finset.univ = R' := by funext j; simp [hyb]
  rw [← this]; exact key _

/-! ## Immunity -/

structure Good (F : Profile ι α → Finset α) : Prop where
  ne : ∀ R, (F R).Nonempty
  ni : Nonimposed F
  opt : ¬ OptimistManipulable F
  pes : ¬ PessimistManipulable F

section imm
variable {F : Profile ι α → Finset α} (hF : Good F)
include hF

lemma agree (R : Profile ι α) (i : ι) (b : Ballot α) :
    ∀ j, j ≠ i → Function.update R i b j = R j := fun j hj => Function.update_of_ne hj _ _

lemma agree' (R : Profile ι α) (i : ι) (b : Ballot α) :
    ∀ j, j ≠ i → R j = Function.update R i b j := fun j hj => (Function.update_of_ne hj _ _).symm

/-- optimist, truth `R` -/
lemma imm_opt (R : Profile ι α) (i : ι) (b : Ballot α) :
    ¬ ∃ x ∈ F (Function.update R i b), ∀ y ∈ F R, (R i).1 x y :=
  fun h => hF.opt ⟨R, _, i, agree hF R i b, h⟩

/-- pessimist, truth `R` -/
lemma imm_pes (R : Profile ι α) (i : ι) (b : Ballot α) :
    ¬ ∃ x ∈ F R, ∀ y ∈ F (Function.update R i b), (R i).1 y x :=
  fun h => hF.pes ⟨R, _, i, agree hF R i b, h⟩

/-- optimist, truth `update R i b` -/
lemma rev_opt (R : Profile ι α) (i : ι) (b : Ballot α) :
    ¬ ∃ x ∈ F R, ∀ y ∈ F (Function.update R i b), b.1 x y := by
  intro h
  apply hF.opt
  refine ⟨Function.update R i b, R, i, agree' hF R i b, ?_⟩
  simpa using h

/-- pessimist, truth `update R i b` -/
lemma rev_pes (R : Profile ι α) (i : ι) (b : Ballot α) :
    ¬ ∃ x ∈ F (Function.update R i b), ∀ y ∈ F R, b.1 y x := by
  intro h
  apply hF.pes
  refine ⟨Function.update R i b, R, i, agree' hF R i b, ?_⟩
  simpa using h

/-- (Z): `x` stays a winner if the new ballot ranks it above every other new winner. -/
lemma keepZ (R : Profile ι α) (i : ι) (b : Ballot α) {x : α} (hx : x ∈ F R)
    (hb : ∀ w ∈ F (Function.update R i b), w ≠ x → b.1 x w) :
    x ∈ F (Function.update R i b) := by
  by_contra hn
  exact rev_opt hF R i b ⟨x, hx, fun y hy => hb y hy (fun h => hn (h ▸ hy))⟩

/-- (Z2): `x` stays a winner if the old ballot ranks it below every other new winner. -/
lemma keepZ2 (R : Profile ι α) (i : ι) (b : Ballot α) {x : α} (hx : x ∈ F R)
    (hb : ∀ w ∈ F (Function.update R i b), w ≠ x → (R i).1 w x) :
    x ∈ F (Function.update R i b) := by
  by_contra hn
  exact imm_pes hF R i b ⟨x, hx, fun y hy => hb y hy (fun h => hn (h ▸ hy))⟩

/-- singleton monotonicity -/
lemma single (R : Profile ι α) (i : ι) (b : Ballot α) {x : α} (hx : F R = {x})
    {y : α} (hy : y ∈ F (Function.update R i b)) : ¬ (R i).1 y x ∧ ¬ b.1 x y := by
  constructor
  · intro h
    exact imm_opt hF R i b ⟨y, hy, fun z hz => by rw [hx, Finset.mem_singleton] at hz; subst hz; exact h⟩
  · intro h
    exact rev_pes hF R i b ⟨y, hy, fun z hz => by rw [hx, Finset.mem_singleton] at hz; subst hz; exact h⟩

/-- two-element lemma: if old and new winners lie in `{u,l}` and both ballots put `u` above `l`,
the winners do not change. -/
lemma eq_of_two (R : Profile ι α) (i : ι) (b : Ballot α) {u l : α} (hul : u ≠ l)
    (hS : F R ⊆ {u, l}) (hT : F (Function.update R i b) ⊆ {u, l})
    (ho : (R i).1 u l) (hb : b.1 u l) : F (Function.update R i b) = F R := by
  set S := F R
  set T := F (Function.update R i b)
  have memS : ∀ w ∈ S, w = u ∨ w = l := fun w hw => by simpa using hS hw
  have memT : ∀ w ∈ T, w = u ∨ w = l := fun w hw => by simpa using hT hw
  have u1 : u ∈ S → u ∈ T := fun h => by
    by_contra hn
    exact rev_opt hF R i b ⟨u, h, fun y hy => by
      rcases memT y hy with rfl | rfl
      · exact absurd hy hn
      · exact hb⟩
  have u2 : u ∈ T → u ∈ S := fun h => by
    by_contra hn
    exact imm_opt hF R i b ⟨u, h, fun y hy => by
      rcases memS y hy with rfl | rfl
      · exact absurd hy hn
      · exact ho⟩
  have l1 : l ∈ S → l ∈ T := fun h => by
    by_contra hn
    exact imm_pes hF R i b ⟨l, h, fun y hy => by
      rcases memT y hy with rfl | rfl
      · exact ho
      · exact absurd hy hn⟩
  have l2 : l ∈ T → l ∈ S := fun h => by
    by_contra hn
    exact rev_pes hF R i b ⟨l, h, fun y hy => by
      rcases memS y hy with rfl | rfl
      · exact hb
      · exact absurd hy hn⟩
  ext w
  constructor
  · intro hw; rcases memT w hw with rfl | rfl
    · exact u2 hw
    · exact l2 hw
  · intro hw; rcases memS w hw with rfl | rfl
    · exact u1 hw
    · exact l1 hw


end imm

/-! ## Unanimity, confinement, pairs -/

/-- `B` is ranked above everything else by every voter. -/
def TopSet (R : Profile ι α) (B : Finset α) : Prop := ∀ i, ∀ p ∈ B, ∀ q ∉ B, (R i).1 p q

lemma hyb_TopSet {R R' : Profile ι α} {B : Finset α} (h : TopSet R B) (h' : TopSet R' B)
    (s : Finset ι) : TopSet (hyb R R' s) B := by
  intro i p hp q hq
  rcases hyb_cases R R' s i with e | e <;> rw [e]
  · exact h i p hp q hq
  · exact h' i p hp q hq

lemma upd_TopSet {R R' : Profile ι α} {B : Finset α} (h : TopSet R B) (h' : TopSet R' B)
    (s : Finset ι) (a : ι) : TopSet (Function.update (hyb R R' s) a (R' a)) B := by
  rw [← hyb_insert]; exact hyb_TopSet h h' _

lemma hyb_old (R R' : Profile ι α) {s : Finset ι} {a : ι} (ha : a ∉ s) : hyb R R' s a = R a := by
  simp [hyb, ha]

noncomputable def firstB (x : α) : Ballot α := lift (mk2 x x) {x}

lemma firstB_rel {x q : α} (hq : q ≠ x) : (firstB x).1 x q := by
  rw [firstB, lift_rel]; left; simp [hq]

/-- the pattern: who prefers `x` to `y`. -/
noncomputable def pat (R : Profile ι α) (x y : α) : Finset ι :=
  Finset.univ.filter fun i => (R i).1 x y

noncomputable def pairProf (x y : α) (C : Finset ι) : Profile ι α :=
  fun i => if i ∈ C then mk2 x y else mk2 y x

lemma pairProf_top {x y : α} (hxy : x ≠ y) (C : Finset ι) : TopSet (pairProf x y C) {x, y} := by
  intro i p hp q hq
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
  unfold pairProf
  split_ifs
  · rcases hp with rfl | rfl
    · exact mk2_first hxy hq.1
    · exact mk2_second hxy hq.1 hq.2
  · rcases hp with rfl | rfl
    · exact mk2_second (Ne.symm hxy) hq.2 hq.1
    · exact mk2_first (Ne.symm hxy) hq.2

section main
variable {F : Profile ι α → Finset α} (hF : Good F)
include hF

lemma unan (x : α) (R : Profile ι α) (hR : ∀ i, ∀ q, q ≠ x → (R i).1 x q) : F R = {x} := by
  obtain ⟨P, hP⟩ := hF.ni x
  refine walk P R (fun Q => F Q = {x}) hP ?_
  intro s a ha hQ
  obtain ⟨w, hw⟩ := hF.ne (Function.update (hyb P R s) a (R a))
  have all : ∀ y ∈ F (Function.update (hyb P R s) a (R a)), y = x := by
    intro y hy
    by_contra hyx
    exact (single hF _ a (R a) hQ hy).2 (hR a y hyx)
  rw [Finset.eq_singleton_iff_unique_mem]
  exact ⟨all w hw ▸ hw, all⟩

lemma conf (B : Finset α) (hB : B.Nonempty) (R : Profile ι α) (hR : TopSet R B) : F R ⊆ B := by
  obtain ⟨b0, hb0⟩ := hB
  have hU : F (fun _ => firstB b0) = {b0} := unan hF b0 _ (fun i q hq => firstB_rel hq)
  refine walk (fun _ => firstB b0) R (fun Q => F Q ⊆ B) (by rw [hU]; simpa using hb0) ?_
  intro s a ha hQ c hc
  by_contra hcB
  exact rev_pes hF _ a (R a) ⟨c, hc, fun y hy => hR a y (hQ hy) c hcB⟩

/-- Pair-IIA: with `{x,y}` on top, the outcome depends only on the pattern. -/
lemma pairIIA {x y : α} (hxy : x ≠ y) (R : Profile ι α) (htop : TopSet R {x, y}) :
    F R = F (pairProf x y (pat R x y)) := by
  have h2 : ({x, y} : Finset α).Nonempty := ⟨x, by simp⟩
  refine (walk R (pairProf x y (pat R x y)) (fun Q => F Q = F R) rfl ?_).symm
  intro s a ha hQ
  rw [← hQ]
  have hS := conf hF _ h2 _ (hyb_TopSet htop (pairProf_top hxy (pat R x y)) s)
  have hT := conf hF _ h2 _ (upd_TopSet htop (pairProf_top hxy (pat R x y)) s a)
  rcases b_total (R a) hxy with h | h
  · refine eq_of_two hF _ a _ hxy hS hT (by rw [hyb_old _ _ ha]; exact h) ?_
    have : a ∈ pat R x y := by simp [pat, h]
    simp only [pairProf, this, ite_true]; exact mk2_first hxy (Ne.symm hxy)
  · have hS' : F (hyb R (pairProf x y (pat R x y)) s) ⊆ {y, x} := by
      rw [Finset.pair_comm]; exact hS
    have hT' : F (Function.update (hyb R (pairProf x y (pat R x y)) s) a
        (pairProf x y (pat R x y) a)) ⊆ {y, x} := by rw [Finset.pair_comm]; exact hT
    refine eq_of_two hF _ a _ (Ne.symm hxy) hS' hT' (by rw [hyb_old _ _ ha]; exact h) ?_
    have : a ∉ pat R x y := by simp [pat, b_asymm _ h]
    simp only [pairProf, this, ite_false]; exact mk2_first (Ne.symm hxy) hxy

end main

lemma top_perm {R : Profile ι α} {x y z : α} (h : TopSet R {x, y, z})
    {B : Finset α} (hB : B = {x, y, z}) : TopSet R B := hB ▸ h

lemma mk3_top' {x y z : α} (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hB : ({a, b, c} : Finset α) = {x, y, z}) (p q : α) (hp : p ∈ ({x, y, z} : Finset α))
    (hq : q ∉ ({x, y, z} : Finset α)) : (mk3 a b c).1 p q := by
  rw [← hB] at hp hq
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
  exact mk3_top hab hac hbc hp hq

/-- `C` is decisive for `x` over `y`. -/
def Dp (F : Profile ι α → Finset α) (x y : α) (C : Finset ι) : Prop := F (pairProf x y C) = {x}

/-! ## Triples on top -/

/-- move `z` below `x` and `y` (if it is not already), keeping everything else. -/
noncomputable def dropZ (R : Profile ι α) (x y z : α) : Profile ι α :=
  fun a => if (R a).1 x z ∧ (R a).1 y z then R a else lift (R a) {x, y}

section triple
variable {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
include hxy hxz hyz

lemma dropZ_xz (R : Profile ι α) (a : ι) : (dropZ R x y z a).1 x z := by
  unfold dropZ; split_ifs with h
  · exact h.1
  · rw [lift_rel]; left; simp [hxz, hyz.symm, hxz.symm]

lemma dropZ_yz (R : Profile ι α) (a : ι) : (dropZ R x y z a).1 y z := by
  unfold dropZ; split_ifs with h
  · exact h.2
  · rw [lift_rel]; left; simp [hxz.symm, hyz.symm]

lemma dropZ_pat (R : Profile ι α) (a : ι) (p q : α) (hp : p = x ∨ p = y) (hq : q = x ∨ q = y) :
    (dropZ R x y z a).1 p q ↔ (R a).1 p q := by
  unfold dropZ; split_ifs with h
  · rfl
  · rw [lift_rel]
    have hp' : p ∈ ({x, y} : Finset α) := by rcases hp with rfl | rfl <;> simp
    have hq' : q ∈ ({x, y} : Finset α) := by rcases hq with rfl | rfl <;> simp
    simp [hp', hq']

lemma dropZ_top3 (R : Profile ι α) (htop : TopSet R {x, y, z}) : TopSet (dropZ R x y z) {x, y, z} := by
  intro a p hp q hq
  unfold dropZ; split_ifs with h
  · exact htop a p hp q hq
  · rw [lift_rel]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
    rcases hp with rfl | rfl | rfl
    · left; simp [hq.1, hq.2.1]
    · left; simp [hq.1, hq.2.1]
    · right; refine ⟨by simp [hxz.symm, hyz.symm, hq.1, hq.2.1], htop a _ (by simp) q (by simp [hq.1, hq.2.1, hq.2.2])⟩

lemma dropZ_top2 (R : Profile ι α) (htop : TopSet R {x, y, z}) : TopSet (dropZ R x y z) {x, y} := by
  intro a p hp q hq
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
  by_cases hqz : q = z
  · subst hqz; rcases hp with rfl | rfl
    · exact dropZ_xz hxy hxz hyz R a
    · exact dropZ_yz hxy hxz hyz R a
  · have := dropZ_top3 hxy hxz hyz R htop a p (by rcases hp with rfl | rfl <;> simp) q
      (by simp [hq.1, hq.2, hqz])
    exact this

lemma dropZ_comm (R : Profile ι α) : dropZ R y x z = dropZ R x y z := by
  funext a; unfold dropZ; rw [Finset.pair_comm]; simp only [and_comm]

lemma pat_dropZ (R : Profile ι α) : pat (dropZ R x y z) x y = pat R x y := by
  ext a; simp [pat, dropZ_pat hxy hxz hyz R a x y (Or.inl rfl) (Or.inr rfl)]

end triple

lemma triple_ne {x y z : α} : ({x, y, z} : Finset α).Nonempty := ⟨x, by simp⟩

section main2
variable {F : Profile ι α → Finset α} (hF : Good F)
include hF

/-- Removal: if `z` does not win, dropping it below `x,y` changes nothing. -/
lemma removal {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (R : Profile ι α)
    (htop : TopSet R {x, y, z}) (hz : z ∉ F R) : F (dropZ R x y z) = F R := by
  refine walk R (dropZ R x y z) (fun Q => F Q = F R) rfl ?_
  intro s a ha hQ
  rw [← hQ]
  have ht' := dropZ_top3 hxy hxz hyz R htop
  have hS := conf hF _ triple_ne _ (hyb_TopSet htop ht' s)
  have hT := conf hF _ triple_ne _ (upd_TopSet htop ht' s a)
  have hzS : z ∉ F (hyb R (dropZ R x y z) s) := by rw [hQ]; exact hz
  have sub : ∀ {U : Finset α}, U ⊆ {x, y, z} → z ∉ U → U ⊆ {x, y} := by
    intro U hU hzU w hw
    have := hU hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hw) hzU
  have hzT : z ∉ F (Function.update (hyb R (dropZ R x y z) s) a (dropZ R x y z a)) := by
    intro hzT
    apply rev_pes hF _ a (dropZ R x y z a)
    refine ⟨z, hzT, fun w hw => ?_⟩
    have := sub hS hzS hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact dropZ_xz hxy hxz hyz R a
    · exact dropZ_yz hxy hxz hyz R a
  have hS2 := sub hS hzS
  have hT2 := sub hT hzT
  rcases b_total (R a) hxy with h | h
  · refine eq_of_two hF _ a _ hxy hS2 hT2 (by rw [hyb_old _ _ ha]; exact h) ?_
    exact (dropZ_pat hxy hxz hyz R a x y (Or.inl rfl) (Or.inr rfl)).2 h
  · rw [Finset.pair_comm] at hS2 hT2
    refine eq_of_two hF _ a _ (Ne.symm hxy) hS2 hT2 (by rw [hyb_old _ _ ha]; exact h) ?_
    exact (dropZ_pat hxy hxz hyz R a y x (Or.inr rfl) (Or.inl rfl)).2 h

/-- Link: a winner `x` stays a winner when the third candidate is dropped. -/
lemma link {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (R : Profile ι α)
    (htop : TopSet R {x, y, z}) (hx : x ∈ F R) : x ∈ F (dropZ R x y z) := by
  refine walk R (dropZ R x y z) (fun Q => x ∈ F Q) hx ?_
  intro s a ha hQ
  have ht' := dropZ_top3 hxy hxz hyz R htop
  have hT := conf hF _ triple_ne _ (upd_TopSet htop ht' s a)
  have memT : ∀ w ∈ F (Function.update (hyb R (dropZ R x y z) s) a (dropZ R x y z a)),
      w ≠ x → w = y ∨ w = z := by
    intro w hw hwx
    have := hT hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact absurd h hwx
    · exact Or.inl h
    · exact Or.inr h
  rcases b_total (R a) hxy with h | h
  · apply keepZ hF _ a _ hQ
    intro w hw hwx
    rcases memT w hw hwx with rfl | rfl
    · exact (dropZ_pat hxy hxz hyz R a x w (Or.inl rfl) (Or.inr rfl)).2 h
    · exact dropZ_xz hxy hxz hyz R a
  · rcases b_total (R a) hxz with h2 | h2
    · -- order y > x > z: nothing changes
      have hyz' : (R a).1 y z := b_trans _ h h2
      have e : dropZ R x y z a = R a := by simp [dropZ, h2, hyz']
      rw [e, ← hyb_old R (dropZ R x y z) ha, Function.update_eq_self]
      exact hQ
    · apply keepZ2 hF _ a _ hQ
      intro w hw hwx
      rw [hyb_old _ _ ha]
      rcases memT w hw hwx with rfl | rfl
      · exact h
      · exact h2


lemma pairIIA_dropZ {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (R : Profile ι α)
    (htop : TopSet R {x, y, z}) :
    F (dropZ R x y z) = F (pairProf x y (pat R x y)) := by
  rw [pairIIA hF hxy _ (dropZ_top2 hxy hxz hyz R htop), pat_dropZ hxy hxz hyz]

/-- Transitivity of the strict relation `x ≻ y ↔ W(x,y) = {x}`. -/
lemma trans3 {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (R : Profile ι α)
    (htop : TopSet R {x, y, z})
    (h1 : F (pairProf x y (pat R x y)) = {x}) (h2 : F (pairProf y z (pat R y z)) = {y}) :
    F (pairProf x z (pat R x z)) = {x} := by
  have hy : y ∉ F R := by
    intro hy
    have := link hF (Ne.symm hxy) hyz hxz R (top_perm htop (by ext; simp; tauto)) hy
    rw [dropZ_comm hxy hxz hyz, pairIIA_dropZ hF hxy hxz hyz R htop, h1] at this
    exact hxy (Finset.mem_singleton.1 this).symm
  have hz : z ∉ F R := by
    intro hz
    have := link hF (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) R (top_perm htop (by ext; simp; tauto)) hz
    rw [dropZ_comm hyz hxy.symm hxz.symm, pairIIA_dropZ hF hyz hxy.symm hxz.symm R
      (top_perm htop (by ext; simp; tauto)), h2] at this
    exact hyz (Finset.mem_singleton.1 this).symm
  have hR : F R = {x} := by
    obtain ⟨w, hw⟩ := hF.ne R
    have all : ∀ v ∈ F R, v = x := by
      intro v hv
      have := conf hF _ triple_ne R htop hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact h
      · exact absurd (h ▸ hv) hy
      · exact absurd (h ▸ hv) hz
    rw [Finset.eq_singleton_iff_unique_mem]; exact ⟨all w hw ▸ hw, all⟩
  have htop' : TopSet R {x, z, y} := top_perm htop (by ext; simp; tauto)
  rw [← pairIIA_dropZ hF hxz hxy hyz.symm R htop', removal hF hxz hxy hyz.symm R htop' hy, hR]

end main2

/-! ## Gibbard's oligarchy -/

section olig
variable {F : Profile ι α → Finset α} (hF : Good F)
include hF

lemma Dp_univ {x y : α} (hxy : x ≠ y) : Dp F x y Finset.univ := by
  apply unan hF x
  intro i q hq; simp only [pairProf, Finset.mem_univ, ite_true]; exact mk2_first hxy hq

lemma not_Dp_empty {x y : α} (hxy : x ≠ y) : ¬ Dp F x y ∅ := by
  intro h
  have : F (pairProf x y (∅ : Finset ι)) = {y} := by
    apply unan hF y
    intro i q hq; simp only [pairProf, Finset.notMem_empty, ite_false]; exact mk2_first hxy.symm hq
  rw [Dp, this] at h
  exact hxy (Finset.singleton_inj.1 h).symm

section dist
variable {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
include hxy hxz hyz

/-- (a) decisive for `(x,y)` implies decisive for `(x,z)`. -/
lemma DA {C : Finset ι} (h : Dp F x y C) : Dp F x z C := by
  let R : Profile ι α := fun i => if i ∈ C then mk3 x y z else mk3 y z x
  have htop : TopSet R {x, y, z} := by
    intro i p hp q hq; simp only [R]; split_ifs
    · exact mk3_top' x y z hxy hxz hyz rfl p q hp hq
    · exact mk3_top' y z x hyz hxy.symm hxz.symm (by ext; simp; tauto) p q hp hq
  have e1 : pat R x y = C := by
    ext i; by_cases hi : i ∈ C <;>
      simp [pat, R, hi, mk3_rel, key3, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have e2 : pat R y z = Finset.univ := by
    ext i; by_cases hi : i ∈ C <;>
      simp [pat, R, hi, mk3_rel, key3, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have e3 : pat R x z = C := by
    ext i; by_cases hi : i ∈ C <;>
      simp [pat, R, hi, mk3_rel, key3, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have := trans3 hF hxy hxz hyz R htop (by rw [e1]; exact h) (by rw [e2]; exact Dp_univ hF hyz)
  rw [e3] at this; exact this

/-- (b) decisive for `(x,y)` implies decisive for `(z,y)`. -/
lemma DB {C : Finset ι} (h : Dp F x y C) : Dp F z y C := by
  let R : Profile ι α := fun i => if i ∈ C then mk3 z x y else mk3 y z x
  have htop : TopSet R {z, x, y} := by
    intro i p hp q hq; simp only [R]; split_ifs
    · exact mk3_top' z x y hxz.symm hyz.symm hxy rfl p q hp hq
    · exact mk3_top' y z x hyz hxy.symm hxz.symm (by ext; simp; tauto) p q hp hq
  have e1 : pat R z x = Finset.univ := by
    ext i; by_cases hi : i ∈ C <;>
      simp [pat, R, hi, mk3_rel, key3, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have e2 : pat R x y = C := by
    ext i; by_cases hi : i ∈ C <;>
      simp [pat, R, hi, mk3_rel, key3, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have e3 : pat R z y = C := by
    ext i; by_cases hi : i ∈ C <;>
      simp [pat, R, hi, mk3_rel, key3, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have := trans3 hF hxz.symm hyz.symm hxy R htop (by rw [e1]; exact Dp_univ hF hxz.symm)
    (by rw [e2]; exact h)
  rw [e3] at this; exact this

/-- decisive sets are closed under intersection. -/
lemma Dinter {C1 C2 : Finset ι} (h1 : Dp F x y C1) (h2 : Dp F y z C2) : Dp F x z (C1 ∩ C2) := by
  let R : Profile ι α := fun i =>
    if i ∈ C1 then (if i ∈ C2 then mk3 x y z else mk3 z x y)
    else (if i ∈ C2 then mk3 y z x else mk3 z y x)
  have htop : TopSet R {x, y, z} := by
    intro i p hp q hq; simp only [R]; split_ifs
    · exact mk3_top' x y z hxy hxz hyz rfl p q hp hq
    · exact mk3_top' z x y hxz.symm hyz.symm hxy (by ext; simp; tauto) p q hp hq
    · exact mk3_top' y z x hyz hxy.symm hxz.symm (by ext; simp; tauto) p q hp hq
    · exact mk3_top' z y x hyz.symm hxz.symm hxy.symm (by ext; simp; tauto) p q hp hq
  have e1 : pat R x y = C1 := by
    ext i; by_cases hi : i ∈ C1 <;> by_cases hj : i ∈ C2 <;>
      simp [pat, R, hi, hj, mk3_rel, key3, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have e2 : pat R y z = C2 := by
    ext i; by_cases hi : i ∈ C1 <;> by_cases hj : i ∈ C2 <;>
      simp [pat, R, hi, hj, mk3_rel, key3, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have e3 : pat R x z = C1 ∩ C2 := by
    ext i; by_cases hi : i ∈ C1 <;> by_cases hj : i ∈ C2 <;>
      simp [pat, R, hi, hj, mk3_rel, key3, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have := trans3 hF hxy hxz hyz R htop (by rw [e1]; exact h1) (by rw [e2]; exact h2)
  rw [e3] at this; exact this

end dist


lemma Dmove (third : ∀ x y : α, ∃ z, z ≠ x ∧ z ≠ y) {x y u v : α} (hxy : x ≠ y) (huv : u ≠ v)
    {C : Finset ι} (h : Dp F x y C) : Dp F u v C := by
  -- from (x,y) to (u',y) for any u' ≠ y
  have step1 : ∀ u', u' ≠ y → Dp F u' y C := by
    intro u' hu'
    by_cases e : u' = x
    · subst e; exact h
    · exact DB hF hxy (Ne.symm e) (Ne.symm hu') h
  -- from (u',y) to (u',v') for any v' ≠ u'
  have step2 : ∀ u' v', u' ≠ y → v' ≠ u' → Dp F u' v' C := by
    intro u' v' hu' hv'
    by_cases e : v' = y
    · subst e; exact step1 u' hu'
    · exact DA hF hu' (Ne.symm hv') (Ne.symm e) (step1 u' hu')
  by_cases hu : u = y
  · subst hu
    obtain ⟨w, hwx, hwu⟩ := third x u
    have h1 : Dp F x w C := DA hF hxy (Ne.symm hwx) (Ne.symm hwu) h
    have h2 : Dp F u w C := DB hF (Ne.symm hwx) hxy hwu h1
    by_cases e : v = w
    · subst e; exact h2
    · exact DA hF (Ne.symm hwu) huv (Ne.symm e) h2
  · exact step2 u v hu (Ne.symm huv)

/-- Every candidate pair has a voter `d` with a veto: Gibbard's oligarchy. -/
lemma exists_veto (third : ∀ x y : α, ∃ z, z ≠ x ∧ z ≠ y) {a0 b0 : α} (hab : a0 ≠ b0) :
    ∃ d : ι, ∀ C : Finset ι, Dp F a0 b0 C → d ∈ C := by
  have hne : (Finset.univ.filter fun C : Finset ι => Dp F a0 b0 C).Nonempty :=
    ⟨Finset.univ, by simp [Dp_univ hF hab]⟩
  obtain ⟨O, hO, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO hmin
  have sub : ∀ C, Dp F a0 b0 C → O ⊆ C := by
    intro C hC
    obtain ⟨z, hz1, hz2⟩ := third a0 b0
    have h1 : Dp F a0 z O := DA hF hab (Ne.symm hz1) (Ne.symm hz2) hO
    have h2 : Dp F z b0 C := DB hF hab (Ne.symm hz1) (Ne.symm hz2) hC
    have h3 : Dp F a0 b0 (O ∩ C) := Dinter hF (Ne.symm hz1) hab hz2 h1 h2
    by_contra hn
    have hlt : (O ∩ C).card < O.card :=
      Finset.card_lt_card ⟨Finset.inter_subset_left, fun hs => hn (fun w hw => (Finset.mem_inter.1 (hs hw)).2)⟩
    exact absurd (hmin _ h3) (not_le.2 hlt)
  obtain ⟨d, hd⟩ : O.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact not_Dp_empty hF hab hO
  exact ⟨d, fun C hC => sub C hC hd⟩

/-- the veto: at any profile with `{x,y}` on top, if `d` prefers `x` then `x` wins. -/
lemma veto (third : ∀ x y : α, ∃ z, z ≠ x ∧ z ≠ y) {a0 b0 : α} (hab : a0 ≠ b0) {d : ι}
    (hd : ∀ C : Finset ι, Dp F a0 b0 C → d ∈ C) {x y : α} (hxy : x ≠ y) (R : Profile ι α)
    (htop : TopSet R {x, y}) (hdx : (R d).1 x y) : x ∈ F R := by
  by_contra hx
  have hsub := conf hF _ ⟨x, by simp⟩ R htop
  have hR : F R = {y} := by
    obtain ⟨w, hw⟩ := hF.ne R
    have all : ∀ v ∈ F R, v = y := by
      intro v hv
      have := hsub hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact absurd (h ▸ hv) hx
      · exact h
    rw [Finset.eq_singleton_iff_unique_mem]; exact ⟨all w hw ▸ hw, all⟩
  have htop' : TopSet R {y, x} := by rw [Finset.pair_comm]; exact htop
  have hD : Dp F y x (pat R y x) := by
    unfold Dp; rw [← pairIIA hF (Ne.symm hxy) R htop', hR]
  have := hd _ (Dmove hF third (Ne.symm hxy) hab hD)
  simp only [pat, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact b_asymm _ hdx this

/-- confinement used in the final walk. -/
lemma conf2 {t u : α} (hut : u ≠ t) {d : ι} (P : Profile ι α) (hPd : P d = mk2 t u)
    (hP : ∀ j, j ≠ d → ∀ q, q ≠ u → (P j).1 u q) : F P ⊆ {t, u} := by
  have hU : F (Function.update P d (mk2 u t)) = {u} := by
    apply unan hF u
    intro j q hq
    by_cases e : j = d
    · subst e; simp only [Function.update_self]; exact mk2_first hut hq
    · rw [Function.update_of_ne e]; exact hP j e q hq
  have eP : Function.update (Function.update P d (mk2 u t)) d (mk2 t u) = P := by
    rw [Function.update_idem, ← hPd, Function.update_eq_self]
  intro w hw
  rw [← eP] at hw
  have := (single hF _ d (mk2 t u) hU hw).2
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra hn; push Not at hn
  exact this (mk2_second (Ne.symm hut) hn.1 hn.2)

/-- The veto player is a weak dictator. -/
lemma nominator (third : ∀ x y : α, ∃ z, z ≠ x ∧ z ≠ y) {a0 b0 : α} (hab : a0 ≠ b0) {d : ι}
    (hd : ∀ C : Finset ι, Dp F a0 b0 C → d ∈ C) : WeakDictator F d := by
  intro R t ht
  obtain ⟨u, hut, -⟩ := third t t
  -- start: pair profile, d prefers t
  let P0 : Profile ι α := pairProf t u {d}
  have h0 : t ∈ F P0 := by
    refine veto hF third hab hd (Ne.symm hut) P0 (pairProf_top (Ne.symm hut) _) ?_
    simp only [P0, pairProf, Finset.mem_singleton, ite_true]; exact mk2_first (Ne.symm hut) hut
  let Q0 : Profile ι α := fun j => if j = d then mk2 t u else mkFL u t
  have hP0d : P0 d = mk2 t u := by simp [P0, pairProf]
  have hQ0d : Q0 d = mk2 t u := by simp [Q0]
  -- walk P0 → Q0
  have h1 : t ∈ F Q0 := by
    refine walk P0 Q0 (fun Q => t ∈ F Q) h0 ?_
    intro s a ha hQ
    have hyb_d : ∀ s', hyb P0 Q0 s' d = mk2 t u := by
      intro s'; rcases hyb_cases P0 Q0 s' d with e | e <;> rw [e]
      · exact hP0d
      · exact hQ0d
    have hyb_j : ∀ s', ∀ j, j ≠ d → ∀ q, q ≠ u → (hyb P0 Q0 s' j).1 u q := by
      intro s' j hj q hq
      rcases hyb_cases P0 Q0 s' j with e | e <;> rw [e]
      · simp only [P0, pairProf, Finset.mem_singleton, hj, ite_false]; exact mk2_first hut hq
      · simp only [Q0, hj, ite_false]; exact mkFL_first hut hq
    by_cases had : a = d
    · subst had
      rw [show Q0 a = hyb P0 Q0 s a by rw [hyb_old _ _ ha, hP0d, hQ0d], Function.update_eq_self]
      exact hQ
    · have hS := conf2 hF hut (hyb P0 Q0 s) (hyb_d s) (hyb_j s)
      have hT := conf2 hF hut (Function.update (hyb P0 Q0 s) a (Q0 a))
        (by rw [← hyb_insert]; exact hyb_d _) (by rw [← hyb_insert]; exact hyb_j _)
      by_contra hn
      apply imm_pes hF _ a (Q0 a)
      refine ⟨t, hQ, fun w hw => ?_⟩
      have := hT hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd hw hn
      · rw [hyb_old _ _ ha]; simp only [P0, pairProf, Finset.mem_singleton, had, ite_false]
        exact mk2_first hut (Ne.symm hut)
  -- walk Q0 → R
  refine walk Q0 R (fun Q => t ∈ F Q) h1 ?_
  intro s a ha hQ
  by_cases had : a = d
  · subst had
    apply keepZ hF _ a _ hQ
    intro w hw hwt; exact ht w hwt
  · apply keepZ2 hF _ a _ hQ
    intro w hw hwt
    rw [hyb_old _ _ ha]; simp only [Q0, had, ite_false]; exact mkFL_last hut hwt

end olig

end TuriMath.DugganSchwartz.Proof

open TuriMath.DugganSchwartz.Proof in
/-- **Duggan–Schwartz theorem** (statement A). -/
theorem TuriMath.DugganSchwartz.main : TuriMath.DugganSchwartz.A.Statement := by
  intro α ι _ _ _ h3 F hne hni hopt hpes
  classical
  have hF : Good F := ⟨hne, hni, hopt, hpes⟩
  have third : ∀ x y : α, ∃ z, z ≠ x ∧ z ≠ y := by
    intro x y
    by_contra h
    push Not at h
    have : (Finset.univ : Finset α) ⊆ {x, y} := fun z _ => by
      by_cases hz : z = x
      · simp [hz]
      · simp [h z hz]
    have := (Finset.card_le_card this).trans (Finset.card_le_two)
    rw [Finset.card_univ] at this
    omega
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨a0⟩ := this
  obtain ⟨b0, hb0, -⟩ := third a0 a0
  obtain ⟨d, hd⟩ := exists_veto hF third (Ne.symm hb0)
  exact ⟨d, nominator hF third (Ne.symm hb0) hd⟩
