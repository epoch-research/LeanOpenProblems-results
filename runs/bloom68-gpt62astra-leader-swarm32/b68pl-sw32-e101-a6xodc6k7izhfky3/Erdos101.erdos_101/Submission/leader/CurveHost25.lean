import Submission.CurveCopies25

/-! The determinant cap and quartet tests used by the bounded-polynomial curve
extraction give true Euclidean pictures, including vertical secants. -/

open scoped Classical EuclideanGeometry
open EuclideanGeometry Finset
namespace Erdos101.FinitePictures25
open Blocks25

noncomputable def planePoint (p : ℝ × ℝ) : ℝ² := WithLp.toLp 2 ![p.1,p.2]

theorem planePoint_injective : Function.Injective planePoint := by
  intro p q h
  exact Prod.ext (congrArg (fun v : ℝ² => v 0) h) (congrArg (fun v : ℝ² => v 1) h)

noncomputable def area (p q r : ℝ × ℝ) : ℝ :=
  (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)

lemma area_of_collinear {A : Set ℝ²} (h : Collinear ℝ A) {p q r : ℝ × ℝ}
    (hp : planePoint p∈A) (hq : planePoint q∈A) (hr : planePoint r∈A) : area p q r=0 := by
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem hp).mp h
  obtain ⟨s,hs⟩ := hv _ hq
  obtain ⟨t,ht⟩ := hv _ hr
  have a : q.1=s*v 0+p.1 := congrArg (fun x : ℝ² => x 0) hs
  have b : q.2=s*v 1+p.2 := congrArg (fun x : ℝ² => x 1) hs
  have c : r.1=t*v 0+p.1 := congrArg (fun x : ℝ² => x 0) ht
  have d : r.2=t*v 1+p.2 := congrArg (fun x : ℝ² => x 1) ht
  rw [area,a,b,c,d]
  ring

lemma on_secant {p q r : ℝ × ℝ} (hpq : p≠q) (h : area p q r=0) :
    ∃ t:ℝ, planePoint r = t • (planePoint q-planePoint p) +ᵥ planePoint p := by
  dsimp only [area] at h
  by_cases hx : q.1=p.1
  · have hy : q.2-p.2≠0 := sub_ne_zero.mpr (fun he => hpq (Prod.ext hx.symm he.symm))
    refine ⟨(r.2-p.2)/(q.2-p.2),?_⟩
    ext i; fin_cases i
    · change r.1=(r.2-p.2)/(q.2-p.2)*(q.1-p.1)+p.1
      rw [hx,sub_self,mul_zero,zero_add]
      rw [hx,sub_self,zero_mul,zero_sub,neg_eq_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hy)
    · change r.2=(r.2-p.2)/(q.2-p.2)*(q.2-p.2)+p.2
      field_simp [hy]; ring
  · have hy := sub_ne_zero.mpr hx
    refine ⟨(r.1-p.1)/(q.1-p.1),?_⟩
    ext i; fin_cases i
    · change r.1=(r.1-p.1)/(q.1-p.1)*(q.1-p.1)+p.1
      field_simp [hy]; ring
    · change r.2=(r.1-p.1)/(q.1-p.1)*(q.2-p.2)+p.2
      field_simp [hy]
      linear_combination h

lemma cap_of_area {V : Type*} [Fintype V] (q : V → ℝ × ℝ)
    (hc : ∀v u : V,v≠u → ((univ : Finset V).filter fun i => area (q v) (q u) (q i)=0).card ≤ 4) :
    NonCollinearFor 5 (Set.range (planePoint ∘ q)) := by
  classical
  intro A hA hfin hcard hline
  obtain ⟨a,b,ha,hb,hab⟩ := (Set.one_lt_ncard_iff hfin).mp (show 1<A.ncard by omega)
  obtain ⟨u,rfl⟩ := hA ha
  obtain ⟨v,rfl⟩ := hA hb
  have huv : u≠v := fun h => hab (congrArg _ h)
  let D := univ.filter (fun p => area (q u) (q v) (q p)=0)
  have hsub : A ⊆ (planePoint ∘ q) '' (↑D) := by
    intro r hr
    obtain ⟨p,rfl⟩ := hA hr
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,area_of_collinear hline ha hb hr⟩,rfl⟩
  have hle := (Set.ncard_le_ncard hsub (D.finite_toSet.image _)).trans (Set.ncard_image_le D.finite_toSet)
  rw [Set.ncard_coe_finset,hcard] at hle
  exact (show ¬5≤4 by decide) (hle.trans (hc u v huv))

lemma quartet_of_area {W V : Type*} (row : W→Fin 4→V) (q : V→ℝ × ℝ)
    (hq : Function.Injective q) (hi : ∀e,Function.Injective (row e))
    (hlin : ∀e i j z,area (q (row e i)) (q (row e j)) (q (row e z))=0) (e : W) :
    Collinear ℝ (Set.range fun j => planePoint (q (row e j))) := by
  rw [collinear_iff_of_mem (Set.mem_range_self (0:Fin 4))]
  refine ⟨planePoint (q (row e 1))-planePoint (q (row e 0)),?_⟩
  rintro p ⟨z,rfl⟩
  exact on_secant (hq.ne ((hi e).ne (by decide))) (hlin e 0 1 z)

/-- This predicate is the expanded `CurveWeb28.MultiCopy`. Using the coefficient
`c` as a parameter lets the same conversion apply to any producer's padding. -/
def Pattern {V W : Type*} (q : W→Fin 4→V) (Z : V→Prop) (k m c b : ℕ) : Prop :=
  ∃ (j : Fin 4) (a : Fin k ↪ V) (T : Finset (Fin k × (Fin 3 → Fin c))) (g : Fin m → Fin c → V),
    (∀i,Z (a i)) ∧ k*k≤b*T.card ∧
    (∀i p,p∈T → ∃w:W,q w j=a p.1 ∧ ∀z,q w (j.succAbove z)=g i (p.2 z)) ∧
    (∀ i i' v v',Used T v → Used T v' → g i v=g i' v' → i=i' ∧ v=v') ∧
    ∀ i j v,Used T v → g i v≠a j

/-- This is the exact obstruction `curve_sparse` needs: choose one fixed pair
`k,m` at each strength, independently of the ambient size, curve, or host. -/
theorem Sparse.no_curve_pattern (h : Sparse) (S : ℕ) : ∃ k m : ℕ,0<k ∧ 0 < m ∧
    ∀{V W : Type*} [Fintype V] (row : W → Fin 4 → V) (q : V → ℝ × ℝ),
    Function.Injective q → (∀w,Function.Injective (row w)) →
    (∀i j : Fin 4,i≠j → Function.Injective (fun w => (row w i,row w j))) →
    (∀w i j z,area (q (row w i)) (q (row w j)) (q (row w z))=0) →
    (∀v u : V,v≠u → ((univ : Finset V).filter fun i => area (q v) (q u) (q i)=0).card ≤ 4) →
    ∀ Z : V→Prop, ¬Pattern row Z k m (3*(2400*S^2*k+1)) (64*S) := by
  obtain ⟨k,m,hk,hm,forbid⟩ := h.no_role (3*(2400*S^2+1)) (64*S)
  refine ⟨k,m,hk,hm,?_⟩
  intro V W _ row q hq hi hp hl hc Z hh
  obtain ⟨j,a,T,g,-,hd,h1,h2,h3⟩ := hh
  let H : RoleWitness row k m (3*(2400*S^2*k+1)) := ⟨j,a,T,g,h1,h2,h3⟩
  let site : V ↪ ℝ² := ⟨planePoint ∘ q,planePoint_injective.comp hq⟩
  exact forbid row (by nlinarith) H hd site (cap_of_area _ hc) hi hp (quartet_of_area row q hq hi hl)

end Erdos101.FinitePictures25

#print axioms Erdos101.FinitePictures25.cap_of_area
#print axioms Erdos101.FinitePictures25.quartet_of_area
#print axioms Erdos101.FinitePictures25.Sparse.no_curve_pattern
