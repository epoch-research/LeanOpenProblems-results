import Submission.FrameMoments

/-! Isolating the upper tail of the degree distribution without changing the
order of the graph. Both the pair error and the witness error are small. -/
namespace E713.Frame
open Finset SimpleGraph
noncomputable section

theorem isolation {n : ℕ} (G : SimpleGraph (Fin n)) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (large : 1 ≤ (h^4/100) * Real.sqrt n)
    (ht : (tail G 2 : ℝ) ≤ h^4/100 * n^2)
    (ha : (1-h^4/100)*scale n ≤ arcs G) :
    ∃ (H : SimpleGraph (Fin n)) (D : ℕ), H ≤ G ∧ (∀ x, deg H x ≤ D) ∧
      Real.sqrt n ≤ D ∧ (D : ℝ) ≤ (1+2*h)*Real.sqrt n ∧
      (cnt (Bad H) + cnt (Dirty H) : ℝ) ≤ 4*h*n^2 := by
  let m := Real.sqrt n
  let e := h^4/100
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have m2 : m^2 = n := Real.sq_sqrt (by positivity)
  have nn : 0 ≤ (n : ℝ) := by positivity
  have eh : e ≤ h/2 := by
    have := pow_le_pow_of_le_one (le_of_lt hh) h1 (show 1 ≤ 4 by decide)
    dsimp [e]; simp only [pow_one] at this; linarith
  have e1 : e ≤ 1 := by linarith
  change 1 ≤ e*m at large
  have oh : 1 ≤ h*m := large.trans (mul_le_mul_of_nonneg_right (by linarith) hm0)
  have mlarge : 2 ≤ m := by nlinarith only [large, mul_le_mul_of_nonneg_right (show e ≤ 1/2 by linarith) hm0]
  have mpos : 0 < m := by linarith
  change (1-e)*((n:ℝ)*m) ≤ arcs G at ha
  change _ ≤ e*(n:ℝ)^2 at ht
  have nmm : (n:ℝ)*m^2 = (n:ℝ)^2 := by rw [m2]; ring
  have up : (∑ x, deg G x ^ 2 : ℕ) ≤ (n:ℝ)^2 + tail G 2 + arcs G := by exact_mod_cast (by simpa using squares_le G : (∑ x, deg G x^2) ≤ n^2 + tail G 2 + arcs G)
  have vm := variance G m
  simp only [Fintype.card_fin, nmm] at vm
  have nvar : 0 ≤ ∑ x, ((deg G x : ℝ)-m)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have aup : (arcs G : ℝ) ≤ 2*n*m := by
    by_contra! big
    have := mul_lt_mul_of_pos_left big (show 0 < 2*m-1 by linarith)
    nlinarith only [this, vm, nvar, up, ht, mul_le_mul_of_nonneg_right e1 (sq_nonneg (n:ℝ)),
      nmm, mul_le_mul_of_nonneg_left mlarge (mul_nonneg nn hm0), m2]
  have aupe : (arcs G : ℝ) ≤ 2*e*n^2 := by
    nlinarith only [aup, mul_le_mul_of_nonneg_right large (mul_nonneg nn hm0),
      congrArg (fun a : ℝ => e*a) nmm]
  have vup : ∑ x, ((deg G x : ℝ)-m)^2 ≤ 5*e*n^2 := by
    nlinarith only [vm,up,ht,aupe,mul_le_mul_of_nonneg_left ha hm0,nmm,
      congrArg (fun a : ℝ => e*a) nmm]
  let D := ⌈(1+h)*m⌉₊
  have ceilD : (1+h)*m ≤ D := Nat.le_ceil _
  have lo : m ≤ D := by nlinarith [mul_nonneg hh.le hm0]
  have hi : (D:ℝ) ≤ (1+2*h)*m := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (1+h)*m by positivity)
    change (D : ℝ) < _ at this; linarith
  let H := isolate G D
  have cut (x : Fin n) : h^2*m*(if D < deg G x then (deg G x:ℝ) else 0) ≤
      2*((deg G x : ℝ)-m)^2 := by
    split_ifs with big
    · have hd : (D:ℝ) < deg G x := by exact_mod_cast big
      have dif : h*m ≤ (deg G x:ℝ)-m := by linarith
      have sm : 0 ≤ h*m := mul_nonneg hh.le hm0
      have le1 : h*(h*m) ≤ (deg G x:ℝ)-m := (by nlinarith only [mul_le_mul_of_nonneg_right h1 sm] : h*(h*m) ≤ h*m) |>.trans dif
      nlinarith only [mul_self_le_mul_self sm dif,
        mul_le_mul_of_nonneg_right le1 (sm.trans dif)]
    · nlinarith only [sq_nonneg ((deg G x:ℝ)-m)]
  have sc := sum_le_sum (s := univ) fun x _ => cut x
  rw [← mul_sum, ← mul_sum] at sc
  have loss : (arcs G:ℝ) ≤ arcs H + 2 * ∑ x, if D < deg G x then (deg G x:ℝ) else 0 := by
    exact_mod_cast isolate_loss G D
  have eco : 20*e ≤ h^3/2 := by
    have h43 := pow_le_pow_of_le_one hh.le h1 (show 3 ≤ 4 by decide)
    dsimp [e]; linarith [pow_nonneg hh.le 3]
  have less : (arcs G:ℝ) - arcs H ≤ h/2*n*m := by
    apply le_of_mul_le_mul_left (a := h^2*m) _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left loss (show 0 ≤ h^2*m by positivity), sc,vup,
      mul_le_mul_of_nonneg_right eco (sq_nonneg (n:ℝ)), congrArg (fun a : ℝ => h^3*a) nmm]
  have lower : (1-h)*((n:ℝ)*m) ≤ arcs H := by
    nlinarith only [ha,less,mul_le_mul_of_nonneg_right eh (mul_nonneg nn hm0)]
  have hsub : H ≤ G := isolate_le G D
  have du : (cnt (Dirty H) : ℝ) ≤ h*n^2 := by
    have h5 : 5*e ≤ h := by dsimp [e]; nlinarith [pow_le_pow_of_le_one hh.le h1 (show 1 ≤ 4 by decide)]
    have d : (cnt (Dirty H):ℝ) ≤ tail H 2 + 2 * arcs H := by exact_mod_cast dirty_le H
    have th : (tail H 2:ℝ) ≤ tail G 2 := by exact_mod_cast tail_mono G hsub 2
    have ah : (arcs H:ℝ) ≤ arcs G := by exact_mod_cast arcs_mono G hsub
    linarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg (n:ℝ))]
  refine ⟨H,D,hsub,isolate_cap G D,lo,hi,?_⟩
  have bal : (cnt (Bad H):ℝ) + (∑ x, deg H x^2 : ℕ) = (n:ℝ)^2 + cnt (Dirty H) := by
    exact_mod_cast (by simpa using balance H : cnt (Bad H) + (∑ x, deg H x^2) = n^2 + cnt (Dirty H))
  have vh := variance H m
  simp only [Fintype.card_fin, nmm] at vh
  have nv : 0 ≤ ∑ x, ((deg H x : ℝ)-m)^2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [vh,nv,bal,du,mul_le_mul_of_nonneg_left lower hm0,nmm,
    congrArg (fun a : ℝ => h*a) nmm]

end
end E713.Frame
