import FormalConjecturesUtil

/-! A finite peeling lemma for extremal incidence descent. Dominant children
keep the potential (marked-edge count)²/(capacity) from decreasing. Thus
balanced stages retain a fixed fraction of the original marks. -/
namespace Erdos101.Peel17

structure Family (X : Type*) where
  count : X → ℕ
  vol : X → ℝ
  vol_pos : ∀ x, 0 < vol x
  count_le : ∀ x, (count x : ℝ) ≤ vol x

variable {X : Type*} (D : Family X)

noncomputable def dens (x : X) : ℝ := D.count x / D.vol x
noncomputable def pot (x : X) : ℝ := D.count x * dens D x
lemma dens_le_one (x : X) : dens D x ≤ 1 := (div_le_one (D.vol_pos x)).mpr (D.count_le x)

lemma pot_le (x : X) : pot D x ≤ D.count x := by
  simpa [pot] using mul_le_mul_of_nonneg_left (dens_le_one D x) (Nat.cast_nonneg (D.count x) : 0 ≤ (D.count x : ℝ))

/-- A capacity using the slot counts of a limiting point may be greater
than the actual active count of its child. -/
structure Children (I : X → Type*) [∀ x, Fintype (I x)] where
  child : (x : X) → I x → X
  cap : (x : X) → I x → ℝ
  vol_le : ∀ x i, D.vol (child x i) ≤ cap x i
  part : ∀ x, ∑ i, D.count (child x i) = D.count x

/-- Usable numerical dominant-child conclusion, with strict descent. -/
def Dominates (x y : X) : Prop :=
  D.count y < D.count x ∧ ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧
    D.vol y ≤ (1-e/2)*D.vol x ∧ (1-e/4)*(D.count x:ℝ) ≤ D.count y

lemma dominant_growth {x y : X} (h : Dominates D x y) :
    dens D x ≤ dens D y ∧ pot D x ≤ pot D y := by
  obtain ⟨_,ε,hε,hε1,hV,hm⟩ := h
  let a := (D.count x : ℝ)
  let b := (D.count y : ℝ)
  have a0 : 0 ≤ a := Nat.cast_nonneg _
  have ε1 : 0 ≤ 1-ε/4 := by linarith
  have ab : a*(1-ε/4) ≤ b := by simpa [a,b,mul_comm] using hm
  have ab2 : a^2 * (1-ε/4)^2 ≤ b^2 := by simpa [mul_pow] using (pow_le_pow_left₀ (mul_nonneg a0 ε1) ab 2)
  constructor
  · change a / D.vol x ≤ b / D.vol y
    apply (div_le_div_iff₀ (D.vol_pos _) (D.vol_pos _)).mpr
    calc a * D.vol y ≤ a*(1-ε/2)*D.vol x := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hV a0
    _ ≤ b * D.vol x := by apply mul_le_mul_of_nonneg_right _ (D.vol_pos _).le; nlinarith [mul_nonneg a0 hε]
  · change a * (a / D.vol x) ≤ b * (b / D.vol y)
    rw [← mul_div_assoc, ← mul_div_assoc, ←sq, ←sq]
    apply (div_le_div_iff₀ (D.vol_pos _) (D.vol_pos _)).mpr
    calc a^2 * D.vol y ≤ (a^2*(1-ε/2))*D.vol x := by
           simpa [mul_assoc] using mul_le_mul_of_nonneg_left hV (sq_nonneg a)
    _ ≤ b^2 * D.vol x := by
      apply mul_le_mul_of_nonneg_right _ (D.vol_pos _).le
      exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ε]) (sq_nonneg a)).trans ab2



/-- Peeling stops at a balanced node by finite descent, without an infinite
product estimate. -/
theorem balanced_descendant (P : X → Prop) {a : ℝ}
    (step : ∀ x, 2 ≤ D.count x → a ≤ dens D x → P x ∨ ∃ y, Dominates D x y) (x : X)
    (hs : a ≤ dens D x) (hb : 2 ≤ pot D x) :
    ∃ y, P y ∧ dens D x ≤ dens D y ∧ pot D x ≤ D.count y := by
  induction x using (measure D.count).wf.induction with
  | h x ih =>
    have hn : 2 ≤ D.count x := by exact_mod_cast hb.trans (pot_le D x)
    rcases step x hn hs with t | ⟨z,hz⟩
    · exact ⟨x,t,le_rfl,pot_le D x⟩
    · obtain ⟨hda,hp⟩ := dominant_growth D hz
      obtain ⟨y,hy,hdy,hmy⟩ := ih z hz.1 (hs.trans hda) (hb.trans hp)
      exact ⟨y,hy,hda.trans hdy,hp.trans hmy⟩

/-- A uniform upper tail bound and arbitrarily large nearly optimal examples
are available with one common critical density. -/
lemma density_threshold {δ : ℝ} (h : ∀ n : ℕ, ∃ x, n ≤ D.count x ∧ δ ≤ dens D x) :
    ∃ γ : ℝ, δ ≤ γ ∧ (∀ ε > 0, ∃ m : ℕ, ∀ x, m ≤ D.count x → dens D x ≤ γ+ε) ∧
      (∀ ε > 0, ∀ n : ℕ, ∃ x, n ≤ D.count x ∧ γ-ε ≤ dens D x) := by
  classical
  let S : Set ℝ := {s | ∀ n : ℕ, ∃ x, n ≤ D.count x ∧ s ≤ dens D x}
  have ds : δ ∈ S := h
  have bound : BddAbove S := ⟨1,fun s hs => by obtain ⟨x,_,hsx⟩ := hs 0; exact hsx.trans (dens_le_one D x)⟩
  refine ⟨sSup S,le_csSup bound ds, ?_, ?_⟩
  · intro ε hε
    by_contra! no
    have z : sSup S + ε ∈ S := fun n => by obtain ⟨x,hx,ht⟩ := no n; exact ⟨x,hx,ht.le⟩
    linarith [le_csSup bound z]
  · intro ε hε n
    obtain ⟨s,hs,ht⟩ := exists_lt_of_lt_csSup (⟨δ,ds⟩ : S.Nonempty)
      (show sSup S - ε < sSup S by linarith)
    obtain ⟨x,hx,hsx⟩ := hs n
    exact ⟨x,hx,ht.le.trans hsx⟩

/-- Near-optimal parents can be peeled to yield a uniformly bounded child
capacity cutoff, accounting for a definite fraction of all root-scale edges.
The cutoff remains fixed as both the parent count and target sample size grow. -/
theorem terminal_extraction {I : X → Type*} [∀ x, Fintype (I x)] (C : Children D I)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hroot : ∀ n : ℕ, ∃ x, n ≤ D.count x ∧ δ ≤ dens D x)
    (split : ∀ x, 2 ≤ D.count x → δ/2 ≤ dens D x →
      (∑ i, C.cap x i) ≤ (1-η)*D.vol x ∨ ∃ y, Dominates D x y) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∃ y, n ≤ D.count y ∧ δ/2 ≤ dens D y ∧
      δ*η/2 * D.vol y ≤ ∑ i, if C.cap y i ≤ B then (D.count (C.child y i):ℝ) else 0 := by
  classical
  obtain ⟨γ,hd,hu,hl⟩ := density_threshold D hroot
  let ε := δ * η / 8
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεd : ε ≤ δ/8 := by dsimp [ε]; nlinarith [mul_le_mul_of_nonneg_left hη1 hδ.le]
  obtain ⟨m,hm⟩ := hu ε hε
  let B := (m+1:ℝ)/(γ+ε)
  have hg : 0 < γ+ε := by linarith
  refine ⟨B,div_pos (by positivity) hg,?_⟩
  intro n
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge ((2/δ) * (n+2:ℝ))
  obtain ⟨x,hx,hopt⟩ := hl ε hε n₀
  have hdx : δ/2 ≤ dens D x := by linarith
  have hk : (n+2:ℝ) ≤ pot D x := by
    have hle : (2/δ) * (n+2:ℝ) ≤ D.count x := hn₀.trans (by exact_mod_cast hx)
    have hp := mul_le_mul_of_nonneg_left hle hδ.le
    have hpc : δ*(2/δ * (n+2:ℝ)) = 2*(n+2:ℝ) := by field_simp
    rw [hpc] at hp
    unfold pot; nlinarith [mul_le_mul_of_nonneg_left hdx (Nat.cast_nonneg (D.count x) : 0 ≤ (D.count x:ℝ))]
  obtain ⟨y,hbal,hdxy,hmy⟩ := balanced_descendant D (fun z => (∑ i, C.cap z i) ≤ (1-η)*D.vol z)
    split x hdx (by linarith)
  refine ⟨y,?_,hdx.trans hdxy,?_⟩
  · exact_mod_cast (show (n:ℝ) ≤ D.count y by linarith)
  have cut (i : I y) : (D.count (C.child y i) : ℝ) ≤
       (if C.cap y i ≤ B then (D.count (C.child y i):ℝ) else 0) + (γ+ε)*C.cap y i := by
    have cap0 := (D.vol_pos _).le.trans (C.vol_le y i)
    split_ifs with h
    · linarith [mul_nonneg hg.le cap0]
    · simp only [zero_add]
      by_cases hr : m ≤ D.count (C.child y i)
      · exact ((div_le_iff₀ (D.vol_pos _)).mp (hm _ hr)).trans
          (mul_le_mul_of_nonneg_left (C.vol_le y i) hg.le)
      · have hB : B < C.cap y i := lt_of_not_ge h
        have ht := (div_lt_iff₀ hg).mp hB
        have hlc : (D.count (C.child y i):ℝ) ≤ m := by exact_mod_cast (Nat.le_of_not_ge hr)
        linarith [mul_comm (C.cap y i) (γ+ε)]
  have hc := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => cut i)
  have hsum : (∑ i, (D.count (C.child y i):ℝ)) = D.count y := by exact_mod_cast C.part y
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum] at hc
  have hv := mul_le_mul_of_nonneg_left hbal hg.le
  have hyd := (le_div_iff₀ (D.vol_pos y)).mp (hopt.trans hdxy)
  have hfac : δ*η/2 ≤ γ - ε - (γ+ε)*(1-η) := by
    dsimp [ε]; nlinarith [mul_le_mul_of_nonneg_right hd hη.le,mul_nonneg hδ.le (sq_nonneg η)]
  linarith [mul_le_mul_of_nonneg_right hfac (D.vol_pos y).le]









end Erdos101.Peel17
