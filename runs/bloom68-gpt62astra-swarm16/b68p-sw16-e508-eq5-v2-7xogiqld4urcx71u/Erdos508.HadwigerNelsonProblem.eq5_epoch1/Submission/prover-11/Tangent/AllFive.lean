import Submission.Tangent.Arc
import Submission.Tangent.Bridge
/-! In a dense open partial proper five-colouring, the five closures have empty total intersection. -/
namespace HN508.AllFive
noncomputable section
open Set Topology Filter HN508.Tangent

private lemma coverClos {O : Fin 5 → Set ℂ} (hd : Dense (⋃ i, O i)) (z : ℂ) :
    ∃ i, z ∈ closure (O i) := by
 have hz := hd z
 rwa [closure_iUnion_of_finite, mem_iUnion] at hz

private lemma two_neigh {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i))
    (hu : ∀ i, ∀ p ∈ O i, ∀ q ∈ O i, ‖p-q‖≠1) (hd : Dense (⋃ i, O i))
    {x : ℂ} (hx : ∀ i, x ∈ closure (O i)) {u : ℂ} (hn : ‖u‖=1) (d : Fin 5) :
    ∃ b : Fin 5, b≠d ∧ x+u ∈ closure (O b) := by
 classical
 by_contra! he
 have ht (b : Fin 5) : ∀ᶠ z in 𝓝 x, b≠d → z+u∉closure (O b) := by
   by_cases hb : b=d
   · exact .of_forall fun _ h => (h hb).elim
   · have hv := isClosed_closure.isOpen_compl.mem_nhds (he b hb)
     have hc : Continuous (fun z : ℂ => z+u) := by fun_prop
     have hh : ∀ᶠ z in 𝓝 x, z+u∉closure (O b) := hc.continuousAt hv
     exact hh.mono fun _ h _ => h
 obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp (hx d) _ (Filter.eventually_all.mpr ht)
 obtain ⟨b,hb⟩ := coverClos hd (z+u)
 have heq : b=d := by by_contra h; exact hz b h hb
 exact HN508.Tangent.closed_open_unit (ho d) (hu d) (heq ▸ hb) hz' (by simpa using hn)

/-- Choose a rotation away from the finitely many relative frontiers of closed circle traces. -/
private lemma generic_rot {n : ℕ} (D : Fin n → Circle) (F : Fin 5 → Set ℂ)
    (hf : ∀ i, IsClosed (F i)) (x : ℂ) : ∃ g : Circle,
    ∀ j i, x+↑(g*D j)∈F i → ∀ᶠ z : ℂ in 𝓝 (↑(g*D j) : ℂ), ‖z‖=1 → x+z∈F i := by
 let B := fun i => {r : Circle | x+(r : ℂ)∈F i}
 have hc : Continuous (fun r : Circle => x+(r:ℂ)) := continuous_const.add continuous_subtype_val
 have hB : ∀ i, IsClosed (B i) := fun i => (hf i).preimage hc
 let E (p : Fin n × Fin 5) := (Homeomorph.mulRight (D p.1)) ⁻¹' (frontier (B p.2))ᶜ
 have ho : ∀ p, IsOpen (E p) := fun p => isClosed_frontier.isOpen_compl.preimage (Homeomorph.mulRight _).continuous
 have hd : ∀ p, Dense (E p) := by
   intro p
   apply Dense.preimage _ (Homeomorph.mulRight _).isOpenMap
   rw [dense_iff_closure_eq, closure_compl, interior_frontier (hB p.2), compl_empty]
 obtain ⟨g,hg⟩ := (dense_iInter_of_isOpen ho hd).nonempty
 refine ⟨g,?_⟩
 intro j i h
 have hh : g*D j ∉ frontier (B i) := mem_iInter.mp hg (j,i)
 have hI : g*D j ∈ interior (B i) := not_not.mp fun hn => hh ((mem_frontier_iff_notMem_interior (show g*D j ∈ B i from h)).mpr hn)
 have hn : ∀ᶠ r : Circle in 𝓝 (g*D j), r ∈ B i := mem_interior_iff_mem_nhds.mp hI
 obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hn
 refine Metric.eventually_nhds_iff.mpr ⟨ε,hε,?_⟩
 intro y hy hny
 exact he (y := (⟨y,mem_sphere_zero_iff_norm.mpr hny⟩ : Circle)) hy

/-- Colour a finite configuration, each site respecting its original closure palette, by a
single generic infinitesimal translation. -/
private lemma cloud_palette {n : ℕ} (z : Fin n → ℂ) {O : Fin 5 → Set ℂ}
    (ho : ∀ i, IsOpen (O i)) (hf : ∀ i, ∀ p ∈ O i, ∀ q ∈ O i, ‖p-q‖≠1) (hd : Dense (⋃ i, O i)) :
    ∃ c : Fin n → Fin 5, (∀ w, z w ∈ closure (O (c w))) ∧
      ∀ w y, ‖z w - z y‖=1 → c w≠c y := by
 classical
 let E (w : Fin n) : Set ℂ := (Homeomorph.addRight (z w)) ⁻¹' (⋃ i, O i)
 have hE : ∀ w, IsOpen (E w) := fun w => (isOpen_iUnion ho).preimage (Homeomorph.addRight _).continuous
 have hed : ∀ w, Dense (E w) := fun w => hd.preimage (Homeomorph.addRight _).isOpenMap
 have hg := dense_iInter_of_isOpen hE hed
 have ht (w : Fin n) (i : Fin 5) : ∀ᶠ a in 𝓝 (0:ℂ), z w ∉ closure (O i) → a+z w∉O i := by
   by_cases hw : z w∈closure (O i)
   · exact .of_forall fun _ h => (h hw).elim
   · have hc : Continuous (fun a : ℂ => a+z w) := by fun_prop
     have h : ∀ᶠ a in 𝓝 (0:ℂ), a+z w ∉ closure (O i) := hc.continuousAt (isClosed_closure.isOpen_compl.mem_nhds (by simpa using hw))
     exact h.mono fun _ hh _ hx => hh (subset_closure hx)
 obtain ⟨a,ha,ha'⟩ := mem_closure_iff_nhds.mp (hg 0) _ (Filter.eventually_all.mpr fun w => Filter.eventually_all.mpr (ht w))
 have hc : ∀ w : Fin n, ∃i, a+z w∈O i := fun w => mem_iUnion.mp (mem_iInter.mp ha' w)
 choose c hcol using hc
 refine ⟨c,(fun w => by_contra fun hh => ha w (c w) hh (hcol w)),?_⟩
 intro w y he heq
 exact hf (c y) _ (heq ▸ hcol w) _ (hcol y) (by simpa using he)

private lemma trans_of_unit_sub {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) : b-a≠a ∧ b-a≠-a := by
 constructor <;> intro hh
 · have heq : b=2*a := by linear_combination hh
   rw [heq,norm_mul,ha] at hb; norm_num at hb
 · have h0 : b=0 := by linear_combination hh
   simp [h0] at hb

/-- No point belongs to all five closures of the dense open partial colour classes. -/
theorem no_common (O : Fin 5 → Set ℂ) (ho : ∀ i, IsOpen (O i))
    (hf : ∀ i, ∀ p ∈ O i, ∀ q ∈ O i, ‖p-q‖≠1) (hd : Dense (⋃ i, O i)) (x : ℂ) :
    ∃ i, x ∉ closure (O i) := by
 classical
 by_contra! hx
 let D (i : Fin 18) : Circle := ⟨spoke i,mem_sphere_zero_iff_norm.mpr (norm_spoke i i.isLt)⟩
 obtain ⟨g,hg⟩ := generic_rot D (fun i => closure (O i)) (fun _ => isClosed_closure) x
 let s (i : ℕ) := (g:ℂ)*spoke i
 let w (j : ℕ) := (g:ℂ)*site j
 have hs (i : ℕ) (hi : i<18) : ‖s i‖=1 := by simp [s,Circle.norm_coe,norm_spoke i hi]
 have hreg (i : ℕ) (hi : i<18) (d : Fin 5) (hp : x+s i ∈ closure (O d)) :
       ∀ᶠ z : ℂ in 𝓝 (s i), ‖z‖=1 → x+z∈closure (O d) := hg ⟨i,hi⟩ d hp
 obtain ⟨f,hfmem,hfd⟩ := cloud_palette (fun j : Fin 46 => x+w j) ho hf hd
 let c (j : ℕ) := f ⟨j%46,Nat.mod_lt _ (by decide)⟩
 have hc (j : ℕ) (hj : j<46) : c j=f ⟨j,hj⟩ := by simp [c,Nat.mod_eq_of_lt hj]
 apply no_spoke_lists c (fun i d => x+s i∈closure (O d))
 · intro i hi d
   exact two_neigh ho hf hd hx (hs i hi) d
 · intro i hi j hj he d hP
   have hv : ‖s j-s i‖=1 := by simpa [s,←mul_sub,norm_mul,Circle.norm_coe,norm_sub_rev (spoke j)] using he
   obtain ⟨h1,h2⟩ := trans_of_unit_sub (hs i hi) (hs j hj)
   have H := arc_sum_not_mem (ho d) (hf d) (hs i hi) hv h1 h2 (hreg i hi d hP.1)
   exact H (by simpa [add_assoc] using hP.2)
 · intro j hj k hk he hsame
   rw [hc _ hj,hc _ hk] at hsame
   apply hfd ⟨j,hj⟩ ⟨k,hk⟩ _ hsame
   simpa [w,← mul_sub,norm_mul,Circle.norm_coe] using he
 · intro i hi j hj he h1 h2 hp
   have hv : ‖w j-s i‖=1 := by simpa [w,s,← mul_sub,norm_mul,Circle.norm_coe] using he
   have h1' : w j-s i ≠ s i := by simpa [w,s,←mul_sub] using h1
   have h2' : w j-s i ≠ -s i := by simpa [w,s,←mul_sub,←mul_neg] using h2
   have H := arc_sum_not_mem (ho (c j)) (hf (c j)) (hs i hi) hv h1' h2' (hreg i hi _ hp)
   apply H
   simpa [add_assoc,hc _ hj] using hfmem ⟨j,hj⟩
end
end HN508.AllFive
