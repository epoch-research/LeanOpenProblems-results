import Submission.Proof.PacketBlockWarren
import Submission.Proof.HamPartitionPool

/-! A mixed-degree sign bound by replication. Thicken the equation of the
curve into `k` nested levels **shared by all representatives**. One ambient
strict-word bound divided by `k` gives the mixed bill, including at singular
and isolated real zeros. No real-curve decomposition theorem is needed. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MvPolynomial HamPartition PacketBlock Set Filter
open scoped Classical Topology
abbrev PP := Poly 2
abbrev XY := V 2

private theorem levels {n : ℕ} (q : Fin n → PP) (F : PP) (nz : F ≠ 0) (x : XY)
    (onF : eval x F = 0) (ok : eval x (wall q) ≠ 0) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, ∃ y ∈ leaf q (code q x), (eval y F)^2 = u := by
  obtain ⟨o,ho⟩ : ∃ o : XY, eval o F ≠ 0 := by
    by_contra! h; exact nz (MvPolynomial.funext fun o ↦ (h o).trans (map_zero _).symm)
  let path (s : ℝ) (i : Fin 2) := x i + s*(o i-x i)
  let line : PP →+* Polynomial ℝ := eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (x i)+Polynomial.X*Polynomial.C (o i-x i))
  have ev (s : ℝ) (p : PP) : (line p).eval s = eval (path s) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [line]
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp => rw [map_mul,Polynomial.eval_mul,hp,map_mul]; congr 1; simp [line,path]
  have non : line F ≠ 0 := fun e ↦ ho (by simpa [path,e] using (ev 1 F).symm)
  let U := leaf q (code q x)
  have good : U ∈ 𝓝 x := (isOpen_leaf ..).mem_nhds ((mem_leaf_iff ..).mpr ⟨ok,rfl⟩)
  have cpath : Continuous path := by dsimp [path]; fun_prop
  have near : ∀ᶠ s in 𝓝 (0:ℝ), path s ∈ U := by
    apply cpath.continuousAt.preimage_mem_nhds; simpa [path] using good
  obtain ⟨d,dp,bd⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨s,hs,nor⟩ := (Ioo_infinite dp).exists_notMem_finset (line F).roots.toFinset
  have hval : eval (path s) F ≠ 0 := fun e ↦ nor (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots non).mpr ((ev s F).trans e)))
  let h (v : ℝ) := (eval (path v) F)^2
  refine ⟨h s,sq_pos_of_ne_zero hval,?_⟩
  intro u hu
  have mem : u ∈ Icc (h 0) (h s) := ⟨by simpa [h,path,onF] using hu.1.le,hu.2.le⟩
  have ch : Continuous h := (F.continuous_eval.comp cpath).pow 2
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc hs.1.le ch.continuousOn mem
  refine ⟨path v,bd ?_,eq⟩; rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hv.1]; exact hv.2.trans_lt hs.2

/-- Sign words of a family with TOTAL cost `E` on an arbitrary nonzero
plane curve of degree `d`. No `d`-dependent constant in front of `d*E`.
The additive constants include the empty menu and constant equations. -/
theorem curve_words {n : ℕ} {I : Type*} [Fintype I] (q : Fin n → PP) (F : PP) (nz : F ≠ 0)
    (x : I → XY) (onF : ∀ i, eval (x i) F = 0) (ok : ∀ i, eval (x i) (wall q) ≠ 0)
    (sep : Function.Injective (fun i ↦ code q (x i))) :
    Fintype.card I ≤ 400*(F.totalDegree+1)*(cost q + F.totalDegree+1) := by
  let e := cost q; let d := F.totalDegree+1; let k := e/d+1
  have dp : 0<d := Nat.succ_pos _
  have kp : 0<k := Nat.succ_pos _
  have lo : e ≤ k*d := by simpa [Nat.mul_comm,k] using (Nat.lt_mul_div_succ e dp).le
  have hi : k*d ≤ e+d := by dsimp only [k]; rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  choose δ pos sample using fun i ↦ levels q F nz (x i) (onF i) (ok i)
  obtain ⟨a,ap,small⟩ := common_small δ pos
  let b : ℝ := a/(2*k+2)
  have bp : 0<b := by dsimp [b]; positivity
  have bsz : b*(2*k+2)=a := div_mul_cancel₀ _ (by positivity)
  have inrange (i : I) (j : Fin k) : b*(2*(j.val:ℝ)+1) ∈ Ioo 0 (δ i) := by
    refine ⟨by positivity,lt_trans ?_ (small i)⟩; rw [←bsz]
    have hj : (j.val:ℝ)<k := by exact_mod_cast j.isLt
    exact mul_lt_mul_of_pos_left (by linarith) bp
  choose y leafY eq using fun (i : I) (j : Fin k) ↦ sample i _ (inrange i j)
  let extra (j : Fin k) : PP := F^2-C (b*(2*(j.val:ℝ)))
  let test : Fin n ⊕ Fin k → PP := Sum.elim q extra
  let pt (ij : I × Fin k) := y ij.1 ij.2
  have val (i : I) (l j : Fin k) : eval (y i l) (extra j) = b*(2*(l.val:ℝ)+1-2*(j.val:ℝ)) := by simp [extra,eq]; ring
  have positive (i : I) (l j : Fin k) : 0 < eval (y i l) (extra j) ↔ j ≤ l := by
    rw [val,mul_pos_iff_of_pos_left bp]; constructor
    · intro h; by_contra! h'; have : (l.val:ℝ)+1 ≤ j.val := by exact_mod_cast h'
      linarith
    · intro h; have : (j.val:ℝ) ≤ l.val := by exact_mod_cast h
      linarith
  have nonz (ij : I × Fin k) (c : Fin n ⊕ Fin k) : eval (pt ij) (test c) ≠ 0 := by
    rcases ij with ⟨i,l⟩; cases c with
    | inl c => exact ((eval_wall_ne_zero ..).mp ((mem_leaf_iff ..).mp (leafY i l)).1) c
    | inr j => change eval (y i l) (extra j) ≠ 0; rw [val]; apply mul_ne_zero bp.ne'; rcases le_or_gt j l with h|h
               · have : (j.val:ℝ) ≤ l.val := by exact_mod_cast h
                 linarith
               · have : (l.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
                 linarith
  have inject : Function.Injective (fun a ↦ word test (pt a)) := by
    rintro ⟨i,l⟩ ⟨i',l'⟩ same; apply Prod.ext
    · apply sep; change code q (x i) = code q (x i'); rw [←((mem_leaf_iff ..).mp (leafY i l)).2,←((mem_leaf_iff ..).mp (leafY i' l')).2]
      exact funext fun j ↦ congrFun same (.inl j)
    · have iff (j : Fin k) := decide_eq_decide.mp (congrFun same (.inr j))
      change ∀ j, (0<eval (y i l) (extra j)) ↔ (0<eval (y i' l') (extra j)) at iff
      simp only [positive] at iff; exact le_antisymm ((iff l).mp le_rfl) ((iff l').mpr le_rfl)
  have cnt := strict_count test pt nonz inject
  have price : cost test ≤ e + k*(2*d) := by
    simp only [cost,test,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]; apply Nat.add_le_add_left
    apply (sum_le_sum (g := fun _ : Fin k ↦ 2*d) ?_).trans_eq (by simp); intro j _
    exact (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans (by dsimp [d]; omega)) (by rw [totalDegree_C]; omega))
  simp only [Fintype.card_prod,Fintype.card_fin] at cnt
  have one : 1 ≤ k*d := Nat.mul_pos kp dp
  have lim : 2*(cost test + 2*2)+1 ≤ 20*(k*d) := by rw [show k*(2*d)=2*(k*d) by ring] at price; omega
  apply Nat.le_of_mul_le_mul_right _ kp
  calc
    Fintype.card I*k ≤ (20*(k*d))^2 := cnt.trans (Nat.pow_le_pow_left lim _)
    _ = (400*d*(k*d))*k := by ring
    _ ≤ (400*d*(e+d))*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)
    _ = _ := by dsimp only [d,e]; ring

end
end Research104.VerticalCut
