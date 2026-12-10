import Submission.QuotientEdges
import Submission.QuotientTransfer
import Submission.QuotientLift

/-!
# Dense-block quotient of the flag capacity gate

`E713.Quotient.extract` is the epsilon/delta interface. It gives the conclusions for
`blockGraph G C` itself. `exists_graph` packages the same conclusion existentially.
All graph statistics (`arcs`, `tail`, `scale`) are those of `Submission.Count`.
-/
namespace E713.Quotient
open Finset Gate SimpleGraph
open scoped Classical
noncomputable section

/-- The order estimates are relative to `n / r k`, in the reals. -/
structure Output (k n : ℕ) {N : ℕ} (B : SimpleGraph (Fin N)) (ε : ℝ) : Prop where
  free : ¬ Split B
  many : (1-ε)*scale N ≤ arcs B
  light : (tail B 2 : ℝ) ≤ ε*(N:ℝ)^2
  orderLo : (1-ε)*n/r k ≤ N
  orderHi : (N:ℝ) ≤ (1+ε)*n/r k

variable {k n N : ℕ} {G : SimpleGraph (Fin n)} {C : Fin N → Finset (Fin n)} {η ε : ℝ}

theorem Output.mono {B : SimpleGraph (Fin N)} (h : Output k n B η) (he : η ≤ ε) : Output k n B ε := by
  refine ⟨h.free,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left he _) (show 0 ≤ scale N by unfold scale; positivity)).trans h.many
  · exact h.light.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left he _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans h.orderLo
  · exact h.orderHi.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right he _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

theorem no_split (H : Input (k := k) G C η) (hk : 1000 ≤ k) (he : η ≤ 1/100) : ¬ Split (blockGraph G C) := by
  rintro ⟨p,l,sep,inc⟩
  have sz (i) : 99*(r k:ℝ) ≤ 100*(C i).card := by
    nlinarith only [H.lo i,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (r k))]
  exact H.free (lift hk (fun i => C (p i)) (fun j => C (l j))
    (fun i j h => H.dis _ _ (p.injective.ne h)) (fun i j h => H.dis _ _ (l.injective.ne h))
    (fun i j => H.dis _ _ (sep i j)) (fun i => sz _) (fun j => sz _)
    (fun i j h => (dense_comm G _ _).mp (inc i j h).2) (fun j => H.supply _))

private theorem order_control {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hη : 0 ≤ η) (he : η ≤ 1/100)
    (a : (1-η)*y ≤ x) (b : (1-η)*x ≤ (1+η)*y) : (1-2*η)*x ≤ y ∧ y ≤ (1+2*η)*x := by
  constructor
  · apply le_of_mul_le_mul_left (a := 1+η) _ (by linarith)
    nlinarith only [b,mul_nonneg (sq_nonneg η) hx]
  · have s := mul_le_mul_of_nonneg_left a (show 0 ≤ 1+2*η by linarith)
    nlinarith only [s,mul_nonneg (mul_nonneg hη (show 0 ≤ 1-2*η by linarith)) hy]

private theorem normalize_edges {R a : ℝ} (hr : 0 < R) (hη : 0 ≤ η) (he : 50000000*η ≤ 1/2)
    (order : (1-η)*N*R ≤ n) (edges : (1-40000000*η)*n*Real.sqrt (R*n) ≤ ((1+η)*R)^2*a) :
    (1-50000000*η)*scale N ≤ a := by
  have one : 0 ≤ 1-η := by linarith
  have sq : (1-η)^2 ≤ 1-η := by nlinarith only [mul_nonneg hη one]
  have root : (1-η)*R*Real.sqrt N ≤ Real.sqrt (R*n) := by
    apply Real.le_sqrt_of_sq_le
    calc _ = (1-η)^2*(R^2*N) := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; ring
         _ ≤ (1-η)*(R^2*N) := mul_le_mul_of_nonneg_right sq (by positivity)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left order hr.le]
  have nd := mul_le_mul order root (mul_nonneg (mul_nonneg one hr.le) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  have cl := mul_le_mul_of_nonneg_left nd (show 0 ≤ 1-40000000*η by linarith)
  have coeff : (1-50000000*η)*(1+η)^2 ≤ (1-40000000*η)*(1-η)^2 := by
    nlinarith only [hη,sq_nonneg η,pow_nonneg hη 3]
  have scaled := mul_le_mul_of_nonneg_right coeff (show 0 ≤ R^2*N*Real.sqrt N by positivity)
  apply le_of_mul_le_mul_left (a := ((1+η)*R)^2) _ (by positivity)
  unfold scale; nlinarith only [edges,cl,scaled]

/-- Explicit finite version. With `4 ≤ η*k` the diagonal loss needs no extra
large-`n` hypothesis. All fifteen clusters in the exclusion of `Split` are distinct. -/
theorem quantitative (H : Input (k := k) G C η) (hk : 1000 ≤ k) (hη : 0 ≤ η)
    (small : 50000000*η ≤ 1/2) (large : 4 ≤ η*k) : Output k n (blockGraph G C) (50000000*η) := by
  have e : η ≤ 1/100 := by linarith
  have hr4 : 4 ≤ (r k:ℝ) := by
    have hh : 1 ≤ k^6 := Nat.one_le_pow _ _ (by omega)
    unfold r; exact_mod_cast (show 4 ≤ 200*k^6 by omega)
  have hr : 0 < (r k : ℝ) := by linarith
  let y := (N:ℝ)*r k
  have hy : 0 ≤ y := by dsimp [y]; positivity
  obtain ⟨sl,su⟩ := sizes H
  have oc := order_control (η := η) (Nat.cast_nonneg (α := ℝ) n) hy hη e (by simpa only [y,← mul_assoc] using sl) (by simpa only [y,← mul_assoc] using su)
  refine ⟨no_split H hk e,normalize_edges hr hη small sl (arcs_bound H hk hη e large),?_,?_,?_⟩
  · have lo (i) : 0.99*(r k:ℝ) ≤ (C i).card := by nlinarith only [H.lo i,mul_le_mul_of_nonneg_right e hr.le]
    have cap_bound : 10*(cap k : ℝ) ≤ 11*r k := by exact_mod_cast (guards hk).2.2.1
    have h := transfer (G := G) C H.dis hr4 lo (cap k) (by linarith)
    have n2 : (n:ℝ) ≤ 2*y := by nlinarith only [oc.1,mul_nonneg (show 0 ≤ 1/2 - 2*η by linarith) (Nat.cast_nonneg (α := ℝ) n)]
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) n2 2) hη
    apply le_of_mul_le_mul_left (a := (r k:ℝ)^2/4) _ (by positivity)
    dsimp only [y] at hu
    nlinarith only [h,H.light,hu,mul_nonneg (mul_nonneg hη (sq_nonneg (N:ℝ))) (sq_nonneg (r k:ℝ))]
  · apply (div_le_iff₀ hr).mpr; change _ ≤ y
    exact (mul_le_mul_of_nonneg_right (by linarith : 1-50000000*η ≤ 1-2*η) (Nat.cast_nonneg _)).trans oc.1
  · apply (le_div_iff₀ hr).mpr; change y ≤ _
    exact oc.2.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

/-- For every target precision choose the partition tolerance and then the gate
threshold, uniformly in the host and in the number of clusters. -/
theorem extract (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n N (G : SimpleGraph (Fin n)) (C : Fin N → Finset (Fin n)),
      Input (k := k) G C η → Output k n (blockGraph G C) ε := by
  let η := min ε 1 / 100000000
  have pos : 0 < η := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have small : 50000000*η ≤ 1/2 := by dsimp [η]; linarith [min_le_right ε 1]
  have le : 50000000*η ≤ ε := by dsimp [η]; linarith [min_le_left ε 1]
  refine ⟨η,pos,max 1000 ⌈4/η⌉₊,?_⟩
  intro k hk n N G C H
  have hceil : ⌈4/η⌉₊ ≤ k := (le_max_right ..).trans hk
  have big := (div_le_iff₀ pos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hceil))
  exact (quantitative H ((le_max_left ..).trans hk) pos.le small (by linarith)).mono le

theorem exists_graph (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n N (G : SimpleGraph (Fin n)) (C : Fin N → Finset (Fin n)),
      Input (k := k) G C η → ∃ B : SimpleGraph (Fin N), Output k n B ε := by
  obtain ⟨η,hη,k₀,h⟩ := extract ε hε
  exact ⟨η,hη,k₀,fun k hk n N G C H => ⟨blockGraph G C,h k hk n N G C H⟩⟩

end
end E713.Quotient
