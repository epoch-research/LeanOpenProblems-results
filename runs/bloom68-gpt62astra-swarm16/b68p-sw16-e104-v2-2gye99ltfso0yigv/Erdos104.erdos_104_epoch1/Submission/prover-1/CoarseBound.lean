import Submission.CoarseIteration
namespace Erdos104.Coarse.Layout
open Filter CircleRadChart MatchingWall MvPolynomial E104Partition
attribute [local instance low] Classical.propDecidable
noncomputable section
variable {E U V : Type*} [DecidableEq E] [DecidableEq U] [DecidableEq V]
def WallLaw (D : Layout E U V) (S₀ : Finset E) (b J R₀ : ℕ) : Prop :=
  ∀ R ≥ R₀, ∀ k ≥ R^b, ∀ S ⊆ S₀, ∀ W, D.Fits S W k →
    ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → f.totalDegree ≤ 16*(R-1) →
      (∀ e ∈ S, eval (vec (D.anchor e)) f = 0) → J*S.card < k^2
def LeafLaw (D : Layout E U V) (S₀ : Finset E) (init : Finset RP) (L d T k₀ : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ X : RP → Finset RP, (∀ a ∈ init, (X a).card ≤ L*k) →
    ∃ hit : Finset E, hit.card ≤ T*init.card*(L*k)^d ∧
      ∀ S ⊆ S₀, ∀ W, D.Fits S W (L*k) → k^2 ≤ L*S.card →
        (∀ e ∈ S, W ⊆ X (D.anchor e)) → (S ∩ hit).Nonempty
omit [DecidableEq E] in
theorem Fits.subset_marks {D : Layout E U V} {S T : Finset E} {W : Finset RP} {n : ℕ}
    (h : D.Fits S W n) (hs : T ⊆ S) : D.Fits T W n where
  mem e he := h.mem e (hs he)
  width := h.width
  rows := (Finset.card_le_card (Finset.image_subset_image hs)).trans h.rows
  cols := (Finset.card_le_card (Finset.image_subset_image hs)).trans h.cols
omit [DecidableEq E] in
theorem Fits.mono_cap {D : Layout E U V} {S : Finset E} {W : Finset RP} {n m : ℕ}
    (h : D.Fits S W n) (hn : n ≤ m) : D.Fits S W m where
  mem := h.mem
  width := h.width.trans hn
  rows := h.rows.trans hn
  cols := h.cols.trans hn
omit [DecidableEq E] in
theorem WallLaw.smallWall {D : Layout E U V} {S₀ S : Finset E} {R R₀ b p L H : ℕ}
    {X : RP → Finset RP} (h : D.WallLaw S₀ b (4*H^3) R₀) (hR : R₀ ≤ R) (hr : 1 ≤ R)
    (hp : b ≤ p) (hL : L ≤ H) (hh : D.Eligible S₀ X R p L S) : D.SmallWall S R := by
  obtain ⟨hS, W, hf, hd, _⟩ := hh
  have Lpos : 0 < L := by by_contra! h0; have := Nat.pow_pos hr (n := 2*p); rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hd; omega
  have hs : R^b ≤ L*R^p := (Nat.pow_le_pow_right hr hp).trans (Nat.le_mul_of_pos_left _ Lpos)
  intro f hnon hdeg
  let Z := S.filter fun e ↦ eval (vec (D.anchor e)) f = 0
  have hZ : Z ⊆ S := Finset.filter_subset ..
  have hsmall := h R hR _ hs _ (hZ.trans hS) W (hf.subset_marks hZ) f hnon hdeg
    (fun _ he ↦ (Finset.mem_filter.mp he).2)
  by_contra! hfail
  change S.card < 4*Z.card at hfail
  have hl : (L*R^p)^2 ≤ 4*H^3*Z.card := calc
    _ = L^2 * R^(2*p) := by rw [mul_comm 2 p, pow_mul, mul_pow]
    _ ≤ L^2*(L*S.card) := Nat.mul_le_mul_left _ hd
    _ ≤ L^2*(L*(4*Z.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfail.le)
    _ = 4*L^3*Z.card := by ring
    _ ≤ _ := by gcongr
  omega
theorem exists_cover_scale (n P : ℕ) (hP : 1 ≤ P) :
    ∃ R : ℕ, 1 ≤ R ∧ n ≤ R^P ∧ R^P ≤ 2^P*(n+1) := by
  let pred (R : ℕ) := 1 ≤ R ∧ n ≤ R^P
  have hp : ∃R, pred R := ⟨n+1, Nat.succ_pos _, (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)⟩
  let R := Nat.find hp
  have hR : pred R := Nat.find_spec hp
  refine ⟨R,hR.1,hR.2,?_⟩
  rcases eq_or_lt_of_le hR.1 with h|h
  · rw [←h, one_pow]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos n)
  · have hmin : ¬pred (R-1) := Nat.find_min hp (by dsimp [R] at *; omega)
    have hn : (R-1)^P < n := by unfold pred at hmin; omega
    calc
      R^P ≤ (2*(R-1))^P := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
theorem master_cap {D : Layout E U V} {S : Finset E} (B : Bisector) (init : Finset RP)
    {R b t L K d T R₀ k₀ : ℕ}
    (hr : 1 ≤ R) (hb : 3 ≤ b) (gap : b*(d+2) < b+2*t) (hscale : 8*K*(weight K L t)^2*65^4 ≤ R)
    (hFit : D.Fits S init (L*R^(b+2*t))) (hd : R^(2*(b+2*t)) ≤ L*S.card)
    (hpair : D.Fibers S K) (hsize : init.card ≤ R^(b+2*t))
    (hR : R₀ ≤ R) (hk : k₀ ≤ R^b)
    (wall : D.WallLaw S b (4*(weight K L t)^3) R₀)
    (leaf : D.LeafLaw S init (weight K L t) d T k₀) :
    R ≤ L * 4^t * K * T * (weight K L t)^(d+2) := by
  let H := weight K L t
  let P := b+2*t
  let X := lists B R init t
  have hL : 0 < L := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, zero_mul] at hd; exact (Nat.not_lt_of_ge hd) (Nat.pow_pos hr)
  have hH : 0 < H := hL.trans_le (weight_mono K L (Nat.zero_le t))
  have width (a : RP) : (X a).card ≤ H*R^b := by
    refine (Nat.le_of_mul_le_mul_left (c := R^(2*t)) ?_ (Nat.pow_pos hr)).trans (Nat.le_mul_of_pos_left _ hH)
    calc
      R^(2*t) * (X a).card ≤ init.card := lists_size ..
      _ ≤ R^(b+2*t) := hsize
      _ = _ := by rw [pow_add, Nat.mul_comm]
  obtain ⟨hit, cost, hleaf⟩ := leaf _ hk X (fun a _ ↦ width a)
  have propagation := bound_of_leaf_hits D B S hit init hr hb hscale hFit hd hpair
    (fun j hj S hs ↦ wall.smallWall hR hr (by omega) (weight_mono K L hj.le) hs)
    (by intro C hC; obtain ⟨hCS,W,hF,hden,hlab⟩ := hC
        exact hleaf C hCS W hF (by rwa [← pow_mul, mul_comm b 2])
          (fun e he ↦ (hlab e he).symm.subset))
  let A := L * 4^t * K * T * H^(d+2)
  have hh : R^(2*P) ≤ A * R^(P+b*(d+2)) := calc
    R^(2*P) ≤ L*S.card := hd
    _ ≤ L * (4^t*(K*(H*R^b)^2)*(S∩hit).card) := Nat.mul_le_mul_left _ propagation
    _ ≤ L * (4^t*(K*(H*R^b)^2)*(T*R^P*(H*R^b)^d)) := by
      gcongr
      exact (Finset.card_le_card Finset.inter_subset_right).trans (cost.trans (by gcongr))
    _ = _ := by
      dsimp only [A]
      rw [pow_add R P (b*(d+2)), pow_mul R b (d+2), pow_add (R^b) d 2, pow_add H d 2,
        mul_pow, mul_pow]
      ring
  have hh' : R * R^(P+b*(d+2)) ≤ A * R^(P+b*(d+2)) := calc
    _ = R^(P+b*(d+2)+1) := (pow_succ' ..).symm
    _ ≤ R^(2*P) := Nat.pow_le_pow_right hr (by dsimp [P] at *; omega)
    _ ≤ _ := hh
  exact Nat.le_of_mul_le_mul_right hh' (Nat.pow_pos hr)
def layers (b d : ℕ) := b*(d+2)+1
def exponent (b d : ℕ) := b+2*layers b d
def wide (b d J : ℕ) := (J+1)*4^(exponent b d + 1)
def lastWeight (b d J K : ℕ) := weight K (wide b d J) (layers b d)
def cutoff (b d J K T R₀ k₀ : ℕ) :=
  let t := layers b d; let P := exponent b d; let L := wide b d J; let H := lastWeight b d J K
  (8*K*H^2*65^4 + R₀ + k₀ + L*4^t*K*T*H^(d+2) + 1)^P
theorem cap_of_laws (B : Bisector) (b d J K T R₀ k₀ : ℕ) (hb : 3 ≤ b) :
    ∀ (D : Layout E U V) (S : Finset E) (init : Finset RP) (n : ℕ),
      D.Fits S init n → n^2 ≤ J*S.card → D.Fibers S K →
      D.WallLaw S b (4*(lastWeight b d J K)^3) R₀ →
      D.LeafLaw S init (lastWeight b d J K) d T k₀ → n ≤ cutoff b d J K T R₀ k₀ := by
  let t := layers b d
  let P := exponent b d
  let L := wide b d J
  let H := lastWeight b d J K
  let M := 8*K*H^2*65^4 + R₀ + k₀ + L*4^t*K*T*H^(d+2) + 1
  intro D S init n hFit hd hpair hw hl
  change n ≤ M^P
  by_cases hn : n=0
  · simp [hn]
  have hP : 1 ≤ P := by dsimp [P, exponent]; omega
  have hL : 0 < L := by dsimp [L, wide]; positivity
  obtain ⟨R,hr,hlo,hup⟩ := exists_cover_scale n P hP
  refine hlo.trans (Nat.pow_le_pow_left ?_ P)
  by_contra! bad
  have hh : 8*K*H^2*65^4 ≤ R := by dsimp only [M] at bad; omega
  have hR₀ : R₀ ≤ R := by dsimp only [M] at bad; omega
  have hk₀ : k₀ ≤ R^b := by
    refine le_trans ?_ (Nat.le_self_pow (by omega) R)
    dsimp only [M] at bad; omega
  have den : R^(2*P) ≤ L*S.card := calc
    R^(2*P) = (R^P)^2 := by rw [Nat.mul_comm 2 P, pow_mul]
    _ ≤ (2^P * (2*n))^2 := Nat.pow_le_pow_left (hup.trans (Nat.mul_le_mul_left _ (by omega))) 2
    _ = 4^(P+1)*n^2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm P 2, pow_mul, pow_succ 4 P]
      norm_num; ring
    _ ≤ 4^(P+1)*(J*S.card) := Nat.mul_le_mul_left _ hd
    _ ≤ L*S.card := by
      change 4^(P+1)*(J*S.card) ≤ (J+1)*4^(P+1)*S.card
      rw [←Nat.mul_assoc, Nat.mul_comm _ J]
      gcongr; omega
  have cap := master_cap B init hr hb (show b*(d+2)<b+2*t by dsimp [t,layers]; omega) hh
    (hFit.mono_cap (hlo.trans (Nat.le_mul_of_pos_left _ hL))) den hpair (hFit.width.trans hlo)
    hR₀ hk₀ hw hl
  change R ≤ L*4^t*K*T*H^(d+2) at cap
  dsimp only [M] at bad; omega
end
end Erdos104.Coarse.Layout
