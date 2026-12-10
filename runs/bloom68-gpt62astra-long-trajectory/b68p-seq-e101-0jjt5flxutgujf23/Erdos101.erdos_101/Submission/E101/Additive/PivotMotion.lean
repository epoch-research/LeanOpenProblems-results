import Submission.E101.Additive.PivotPacket

/-! The linearized marked incidences in affine charts for **all 198 wires**.
Eliminating output profiles here is a bound on the kernel of this map:
no assumption about dimensions of a realization variety is used. -/
noncomputable section
namespace E101.Terminal.Pivot
open Role Matrix LinearMap Module
set_option maxRecDepth 8000
abbrev State := (r : Role) → Fin (2*r.count) → ℝ
abbrev Equations := Bool → Cell → ℝ

def endL (r) (j : Slot r) (k : Fin 2) : State →ₗ[ℝ] ℝ :=
  (LinearMap.proj (φ := fun _ : Fin (2*r.count) => ℝ) (endIdx j k)).comp
    (LinearMap.proj (φ := fun r : Role => Fin (2*r.count) → ℝ) r)
def along (r) (j : Slot r) (w : ℝ) := (1-w) • endL r j 0 + w • endL r j 1
def site (p : Point ℝ) (r : Role) (i : Cell) :=
  along r (slot r i) (if r=B then p.eval (x i) else p.eval (y i))
def jac (p : Point ℝ) : State →ₗ[ℝ] Equations := LinearMap.pi fun b =>
  LinearMap.pi fun i => site p (out b) i - site p A i - p.eval (rho b) • site p B i

theorem jac_zero_iff (p : Point ℝ) (v : State) : v ∈ (jac p).ker ↔
    ∀ b i, site p (out b) i v = site p A i v + p.eval (rho b)*site p B i v := by
  change ((jac p) v = 0) ↔ _
  simp only [funext_iff,jac,LinearMap.pi_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,Pi.zero_apply]; grind

private def axisPick (r) (j : Slot r) (k : Fin 2) :=
  if k=0 then endL r j 0 else endL r j 1 - endL r j 0

def restrictAxis : State →ₗ[ℝ] (Fin 180 → ℝ) := LinearMap.pi fun c =>
  if c.val<90 then axisPick A (Fin.ofNat 45 (c.val/2)) (Fin.ofNat 2 c.val)
  else axisPick B (Fin.ofNat 45 ((c.val-90)/2)) (Fin.ofNat 2 c.val)

theorem pick_a (v : State) (j k) : restrictAxis v (ai j k) = axisPick A j k v := by
  have hj := j.isLt; change _ < 45 at hj
  have e : Fin.ofNat 45 ((ai j k).val/2) = j := Fin.ext (by change ((2*j.val+k.val)/2)%45=j.val; omega)
  have f : Fin.ofNat 2 (ai j k).val = k := Fin.ext (by change (2*j.val+k.val)%2=k.val; omega)
  simp only [restrictAxis,LinearMap.pi_apply,if_pos (show (ai j k).val<90 by dsimp [ai]; omega),e,f]

theorem pick_b (v : State) (j k) : restrictAxis v (bi j k) = axisPick B j k v := by
  have hj := j.isLt; change _ < 45 at hj
  have e : Fin.ofNat 45 (((bi j k).val-90)/2) = j := Fin.ext (by change (((90+2*j.val+k.val)-90)/2)%45=j.val; omega)
  have f : Fin.ofNat 2 (bi j k).val = k := Fin.ext (by change (90+2*j.val+k.val)%2=k.val; omega)
  simp only [restrictAxis,LinearMap.pi_apply,if_neg (show ¬(bi j k).val<90 by dsimp [bi]; omega),e,f]

private theorem row_action {ι : Type} [Fintype ι] [DecidableEq ι] (p : Point ℝ) (v : ι → ℝ) (l : List (ι × Expr)) :
    ∑ j, p.eval (entry j l)*v j = (l.map (fun t => p.eval t.2 * v t.1)).sum := by
  induction l with
  | nil => simp [entry]
  | cons t l ih =>
    obtain ⟨k,e⟩ := t
    simp only [List.map_cons,List.sum_cons,← ih,entry]
    have he : p.eval e * v k = ∑ j, if k=j then p.eval e * v j else 0 := by simp
    rw [he,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp_all [add_mul]

private theorem site_action (p : Point ℝ) (b : Bool) (i : Cell) (v : State) (w : Expr) :
    ((siteRow b i w).map (fun t => p.eval t.2*restrictAxis v t.1)).sum =
      p.eval w * (site p A i v + p.eval (rho b)*site p B i v) := by
  simp +decide [siteRow,site,axisPick,pick_a,pick_b,along]; ring

theorem axis_of_motion (p : Point ℝ) {v : State} (hv : v ∈ (jac p).ker) :
    restrictAxis v ∈ (matrix p axis).mulVecLin.ker := by
  apply funext; intro n
  change ∑ j, p.eval (entry j (axisRow n)) * restrictAxis v j = 0
  rw [row_action]; unfold axisRow
  have hs := triple_spec n
  generalize hg : triple n = g at hs ⊢
  obtain ⟨b,i,j,k⟩ := g
  simp only [List.map_append,List.sum_append,site_action,← (jac_zero_iff p v).mp hv]
  have ob : out b ≠ B := by cases b <;> decide
  simp [site,along,ob,hs.1,hs.2]; ring

private theorem ends_zero (p : Point ℝ) {v : State} (h : Regular p) (hv : v ∈ (jac p).ker)
    (ha : restrictAxis v = 0) : v=0 := by
  have za (j : Slot A) : endL A j 0 v = 0 ∧ endL A j 1 v = 0 := by
    have a := congrFun ha (ai j 0); have b := congrFun ha (ai j 1)
    rw [pick_a] at a b; simp [axisPick] at a b; exact ⟨a,by linarith⟩
  have zb (j : Slot B) : endL B j 0 v = 0 ∧ endL B j 1 v = 0 := by
    have a := congrFun ha (bi j 0); have b := congrFun ha (bi j 1)
    rw [pick_b] at a b; simp [axisPick] at a b; exact ⟨a,by linarith⟩
  have zo (b : Bool) (j : Slot (out b)) : endL (out b) j 0 v = 0 ∧ endL (out b) j 1 v = 0 := by
    have H := (jac_zero_iff p v).mp hv b
    obtain ⟨i,k,hh⟩ : ∃ i k, slot (out b) i=j ∧ slot (out b) k=j ∧ slot B i ≠ slot B k :=
      ⟨_,_,pairSites_spec b j⟩
    have neq : p.eval (y i) ≠ p.eval (y k) := fun e => hh.2.2 (h.levels B e)
    have hi := H i; have hk := H k
    simp [site,along,show out b ≠ B by cases b <;> decide,hh, (za _).1,(za _).2,(zb _).1,(zb _).2] at hi hk
    have d : (p.eval (y i)-p.eval (y k)) * (endL (out b) j 1 v - endL (out b) j 0 v)=0 := by linear_combination hi-hk
    have e := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr neq))
    rw [e] at hi; constructor <;> nlinarith only [hi,e]
  funext r n
  let j : Slot r := ⟨n.val/2,by omega⟩
  let k : Fin 2 := ⟨n.val%2,by omega⟩
  have he : endIdx j k = n := Fin.ext (by dsimp [j,k,endIdx]; omega)
  rw [← he]; change endL r j k v = 0
  have pair : endL r j 0 v = 0 ∧ endL r j 1 v = 0 := by cases r; exacts [za j,zb j,zo false j,zo true j]
  rcases (show k=0 ∨ k=1 by omega) with e | e
  · simpa only [e] using pair.1
  · simpa only [e] using pair.2

theorem dim_motion_le_axis {p : Point ℝ} (h : Regular p) :
    finrank ℝ (jac p).ker ≤ finrank ℝ (matrix p axis).mulVecLin.ker := by
  let F := (restrictAxis.comp (jac p).ker.subtype).codRestrict (matrix p axis).mulVecLin.ker
    (fun v => axis_of_motion p v.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := F)
  apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
  intro v e; exact Subtype.ext (ends_zero p h v.property (congrArg Subtype.val e))

end E101.Terminal.Pivot
