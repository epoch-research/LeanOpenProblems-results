import Submission.HTRecPalette713
import Submission.HTPatchLinks713
import Submission.HTPatchPlant713
import Submission.HeavyPatchFamily713

/-! Recurrent capacity-obstructing entries are impossible in ordinary heavy-tag-free
hosts. All thresholds are chosen with fixed integer parameters, before the order and
the particular graph(s). -/
namespace HTRec713
open HTTrain713 HTMaskLift713 HeavyTag713.PatchFamily Finset Filter SimpleGraph
open scoped Classical

private theorem clash_eq {V : Type*} [Fintype V] (Γ : SimpleGraph V) (x y : V) :
    Clashes Γ x y ↔ y ∈ halo Γ x := (mem_halo_iff Γ x y).symm

private theorem clash_bound {V : Type*} [Fintype V] (Γ : SimpleGraph V) {C : ℕ}
    (hC : ∀ x, Γ.degree x ≤ C) (x : V) :
    (univ.filter (Clashes Γ x)).card ≤ (C+1)^2 := by
  have he : univ.filter (Clashes Γ x) = halo Γ x := by
    ext y
    simp [clash_eq]
  rw [he]
  exact card_halo_le Γ hC x

private theorem clash_count {V : Type*} [Fintype V] (G Γ : SimpleGraph V) {C : ℕ}
    (hC : ∀ x, Γ.degree x ≤ C) :
    (relset (fun x y => G.Adj x y ∧ Clashes Γ x y)).card ≤ Fintype.card V * (C+1)^2 := by
  convert! intersecting_arcs_le G Γ hC using 4
  ext p; simp [relset, Clashes, patch, closedPatch]

private theorem partition_count {V A : Type*} [Fintype V] [Fintype A] (G Γ : SimpleGraph V)
    (k : ℕ) (color : V → V → A) :
    (relset (Bad k G Γ)).card ≤ (relset (fun x y => G.Adj x y ∧ Clashes Γ x y)).card +
    ∑ a, (relset (fun x y => Bad k G Γ x y ∧ ¬Clashes Γ x y ∧ color x y = a)).card := by
  classical
  let P := relset (fun x y => Bad k G Γ x y ∧ ¬Clashes Γ x y)
  let D := relset (fun x y => G.Adj x y ∧ Clashes Γ x y)
  have hs : relset (Bad k G Γ) ⊆ D ∪ P := by
    rintro ⟨x,y⟩ h
    have bad : Bad k G Γ x y := (mem_filter.mp h).2
    by_cases hC : Clashes Γ x y
    · exact mem_union_left _ (by simpa [D, relset] using And.intro bad.1 hC)
    · exact mem_union_right _ (by simpa [P, relset] using And.intro bad hC)
  have hc := card_le_card hs |>.trans (card_union_le _ _)
  have sumEq := card_eq_sum_card_fiberwise (s := P) (t := (univ : Finset A))
    (f := fun p : V × V => color p.1 p.2) (by simp)
  rw [sumEq] at hc
  convert! hc using 3
  congr 1
  ext p
  simp [P, relset, and_assoc]

/-- Capacity-obstructing directed flags have vanishing mass on the `n√n` scale at
fixed parameters. No assumptions of symmetry or transitivity of the host are used. -/
theorem sparse (k K M L C : ℕ) (ζ : ℝ) (hζ : 0 < ζ) : Sparse k K M L C ζ := by
  classical
  obtain ⟨H,hH,pal⟩ := exists_palette k C
  let c := (C+1)^2
  let e := ζ/(2*H)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨t,plant⟩ := exists_support_copy 100 (branches k) c
  obtain ⟨μ,hμ,links⟩ := exists_dense_links K M L t e he
  have ten : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [links, plant μ hμ, ten.eventually_gt_atTop ((2*c:ℝ)/ζ)] with n links plant hn
  intro G Γ inp
  rcases inp with ⟨hfree,hdeg,htail,hΓ⟩
  obtain ⟨color, lift⟩ := pal G Γ hΓ
  let R (a : Fin H) (x y : Fin n) := Bad k G Γ x y ∧ ¬Clashes Γ x y ∧ color x y = a
  have cs (a : Fin H) : ((relset (R a)).card : ℝ) ≤ e*n*Real.sqrt n := by
    by_contra! ex
    have pos : 0 < (relset (R a)).card := by
      exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ e * n * Real.sqrt n) ex)
    obtain ⟨p,hp⟩ := card_pos.mp pos
    obtain ⟨X,Y,mn,d⟩ := links G (R a) hdeg htail (fun _ _ hr => hr.1.1) ex.le
    have sup := plant (R a) (Clashes Γ) X Y
      (fun _ _ h d => h d.symm) (fun x => (clash_eq Γ x x).mpr ((mem_halo_iff Γ x x).mpr (by
        rw [not_disjoint_iff]; exact ⟨x, by simp [closedPatch], by simp [closedPatch]⟩)))
      (clash_bound Γ hΓ) (fun _ _ h => h.2.1) mn d
    exact hfree (lift a ⟨p.1,p.2,by simpa [relset, R] using hp⟩ sup)
  have sum := Finset.sum_le_sum (s := (univ : Finset (Fin H))) fun a _ => cs a
  have cnt := partition_count G Γ k color
  have cc := clash_count G Γ hΓ
  have cnt' : ((relset (Bad k G Γ)).card : ℝ) ≤ n*(c:ℝ) + ∑ a, ((relset (R a)).card : ℝ) := by
    exact_mod_cast cnt.trans (Nat.add_le_add_right ((show _ ≤ n*c by simpa [Fintype.card_fin,c] using cc)) _)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have hH' : (H:ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have ec : (H:ℝ) * (e*n*Real.sqrt n) = (ζ/2)*n*Real.sqrt n := by
    dsimp [e]; field_simp
  rw [ec] at sum
  have hcn := (div_lt_iff₀ hζ).mp hn
  have hc' : (c:ℝ) ≤ ζ/2*Real.sqrt n := by linarith
  calc _ ≤ (n:ℝ)*(c:ℝ) + (ζ/2)*n*Real.sqrt n := cnt'.trans (by gcongr)
       _ ≤ (n:ℝ)*(ζ/2*Real.sqrt n) + (ζ/2)*n*Real.sqrt n := by gcongr
       _ = _ := by ring

end HTRec713
