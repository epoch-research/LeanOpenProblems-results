import Submission.E97Interface
import Submission.E97Anchors
import Submission.E97Perturb

/-! The perturbation model initiated by a finite point-line seed. -/

namespace E97D

theorem model_exists {n : ℕ} (seed : Seed n) : Nonempty (Model n) := by
  classical
  let I := Fin n
  let J := Fin n × Fin 4
  let p : J → I := Prod.fst
  let b : J → I := fun e => seed.dst e.1 e.2
  have hu : ∀ e f : J, p e = p f → b e = b f → e = f := by
    rintro ⟨i,s⟩ ⟨j,t⟩ (rfl : i = j) h
    exact congrArg (Prod.mk i) (seed.dstinj i h)
  obtain ⟨c,hc,-,U,V,hi,hAV⟩ := anchor_parameters seed.X seed.g seed.Xinj
  let α := c / (2*(1+c))
  let β := 1 / (2*(1+c))
  have ha : 0 < α := by dsimp [α]; positivity
  have hb : 0 < β := by dsimp [β]; positivity
  have hba : α + β = 1/2 := by dsimp [α, β]; field_simp; ring
  have hcα : (1+c) * (2*α) = c := by dsimp [α]; field_simp
  let d : J → ℝ := fun e => seed.X (b e) - seed.X (p e)
  let κ : J → ℝ := fun e => 2*α*d e
  have hk (e : J) : κ e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha.ne')
      (sub_ne_zero.mpr (seed.Xinj.ne (seed.no_loop e.1 e.2)))
  obtain ⟨δ, v, hv, hsep⟩ := Perturb.split_exists p b κ hk hu seed.X U β hb.le (by linarith) hi
  let xx := Perturb.abscissa seed.X b v
  let hh := Perturb.height U β b v
  refine ⟨{ c := c, hc := hc, x := xx, H := hh, V := fun i => V i + δ i,
            dst := seed.dst, support := fun a b hab => hsep b a hab.symm,
            direct := ?_, inverse := ?_, transv := ?_ }⟩
  · intro i s
    let e := (i,s)
    have hA := hAV i (b e) (by simpa only [add_comm, mul_comm] using seed.eq_polar i s)
    have hQ := (hv e).1
    change v e ^ 2 + 2*(2*α*(seed.X (b e) - seed.X i))*v e + 2*δ i = 0 at hQ
    change U (b e) - V i = α * (seed.X (b e) - seed.X i)^2 at hA
    change U (b e)-β*v e^2 = V i+δ i + α * (seed.X (b e) + v e - seed.X i)^2
    linear_combination hA - hQ/2 - (v e)^2 * hba
  · intro i s
    let e := (i,s)
    change U (b e)-β*v e^2 = U (b e) - β * (seed.X (b e)+v e-seed.X (b e))^2
    ring
  · intro i s
    let e := (i,s)
    have h := mul_ne_zero (show 1+c ≠ 0 by positivity) (hv e).2
    convert h using 1
    change c*(seed.X (b e)+v e-seed.X i)+(seed.X (b e)+v e-seed.X (b e)) =
      (1+c)*(v e + 2*α*(seed.X (b e)-seed.X i))
    linear_combination -(seed.X (b e)-seed.X i)*hcα

end E97D
