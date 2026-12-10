import Submission.E713.PLBDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Undoing the isotope. The original involutions let us test the additive
product equation again at `(x, x*y)`. Column symmetry then changes `(y,x*y)`
into an independent pair, so the common sum is nearly constant. -/
noncomputable section
open Filter Topology
namespace Erdos713Partial.Prism.PLB

lemma undo_isotope {hs : Hosts} (h : Covered hs) (b : ∀ i, Base (V hs i))
    (c : ∀ i, Chart (V hs i))
    (law : UA (fun i (p : V hs i × V hs i) ↦ (c i).law (h.t i) (b i) p.1 p.2)) :
    ∃ g : ∀ i, (c i).K, UA (fun i (p : V hs i × V hs i) ↦
      letI := (c i).grp
      (c i).f ((h.t i).tr p.1 p.2) = g i - (c i).f p.1 - (c i).f p.2) := by
  let : ∀ i, AddCommGroup (c i).K := fun i ↦ (c i).grp
  let W i (y : V hs i) := (c i).f ((b i).twist y) + (c i).f y
  have twice := law.and (law.comp_rows fun i x ↦ (h.t i).tr x)
  have col : UA (fun i (p : V hs i × V hs i) ↦ W i p.2 = W i ((h.t i).tr p.2 p.1)) := by
    apply (twice.and h.cover).mono
    rintro i ⟨x,y⟩ ⟨⟨a,d⟩,hd⟩
    let L := (h.t i).tr; let f := (c i).f; let R := (b i).twist
    change f (R (L x y)) = f x + f y at a
    change f (R (L x (L x y))) = f x + f (L x y) at d
    rw [show L x (L x y) = y from (h.t i).inv x y] at d
    change f (R y) + f y = f (R (L y x)) + f (L y x)
    rw [← (show L x y = L y x from (h.t i).comm hd), d, a]; abel
  have independent : UA (fun i (p : V hs i × V hs i) ↦ W i p.2 = W i p.1) := by
    apply (col.prod_swap.comp_rows (fun i x ↦ (h.t i).tr x)).mono
    rintro i ⟨x,y⟩ e
    change W i x = W i ((h.t i).tr x ((h.t i).tr x y)) at e
    rw [(h.t i).inv] at e; exact e.symm
  let err i := rate (fun p : V hs i × V hs i ↦ W i p.2 ≠ W i p.1)
  have pick : ∀ᶠ i in atTop, ∃ g : (c i).K, rate (fun y ↦ W i y ≠ g) ≤ err i := by
    filter_upwards [eventually_nonempty hs] with i hi
    obtain ⟨j,hj⟩ := exists_row_rate_le (fun p : V hs i × V hs i ↦ W i p.2 ≠ W i p.1)
    exact ⟨W i j, hj⟩
  obtain ⟨g,hg⟩ := selectEventually (fun i ↦ (0 : (c i).K)) pick
  have one : UA (fun i y ↦ W i y = g i) := UA.of_rate_le independent hg
  refine ⟨g,(law.and ((one.prod_snd (Y := V hs)).comp_rows fun i x ↦ (h.t i).tr x)).mono ?_⟩
  rintro i ⟨x,y⟩ ⟨eq,w⟩
  let z := (h.t i).tr x y; let f := (c i).f
  change f ((b i).twist z) = f x + f y at eq
  change f ((b i).twist z) + f z = g i at w
  change f z = g i - f x - f y
  rw [eq] at w; rw [← w]; abel

end Erdos713Partial.Prism.PLB
