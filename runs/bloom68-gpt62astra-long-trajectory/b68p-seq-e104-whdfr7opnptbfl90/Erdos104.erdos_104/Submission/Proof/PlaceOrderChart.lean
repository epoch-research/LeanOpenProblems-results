import Submission.Proof.PlaceOrderCells
import Submission.Proof.PlaceOrderReadout
import Submission.Proof.PlaceOrderProbe
/-! # Static input and actual first-split surfaces -/
namespace PlaceOrder
noncomputable section
open SecantZoom Finset
open scoped Classical
variable {k : Type*} [Field k] {T : Table}
structure Profile (k : Type*) where
  round : Bool
  a : k
  b : k
  deriving DecidableEq

def Profile.On (G : Profile k) (u : Point k) := if G.round then Bar u (G.a,G.b) else u.2=G.a*u.1+G.b

def Reads (T : Table) (A B : ℂ → Profile k) (V : ℂ → k) (z : ℂ → Point k) := ∀ h ∈ T.sites,
    (A (T.w h 0)).On (z h) ∧ (B (T.w h 1)).On (z h) ∧ (z h).1=V (T.w h 2)

def Charted (T : Table) := ∃ (A B : ℂ → Profile ℂ) (V : ℂ → ℂ) (z : ℂ → Point ℂ), Reads T A B V z ∧ Set.InjOn z T.sites
/-- Only the site-injective degree-one rational chart, including affine graphs.
No slope, key or profile needs to identify a physical label. -/
abbrev Chart := Law Charted

theorem Chart.affine (H : Chart) : SecantZoom.StaticChart := by
  intro e he; obtain ⟨N,b⟩ := H.threshold he; refine ⟨N,fun n hn T hp l F z reads inj => b n hn T hp ?_⟩
  exact ⟨fun p => ⟨false,l.s p,F.i p⟩,fun p => ⟨false,l.t p,F.j p⟩,F.v,z,reads,inj⟩

/-- Embed only the finite coefficient/reading subfield, never the whole residue field. -/
theorem charted_of_reads [CharZero k] {A B : ℂ → Profile k} {V : ℂ → k} {z : ℂ → Point k}
    (r : Reads T A B V z) (inj : Set.InjOn z T.sites) : Charted T := by
  let gens := T.pins.biUnion (fun p => { (A p).a,(A p).b,(B p).a,(B p).b,V p }) ∪ T.sites.biUnion (fun h => {(z h).1,(z h).2})
  let F := Subfield.closure (gens:Set k); let φ := (embeds_finite_part gens).some
  let f (x:k) : ℂ := if h : x ∈ F then φ ⟨x,h⟩ else 0
  let lift (G : Profile k) : Profile ℂ := ⟨G.round,f G.a,f G.b⟩
  have fm {x} (hx : x∈F) : f x=φ ⟨x,hx⟩ := dif_pos hx
  have site {h} (hh : h ∈ T.sites) : (z h).1 ∈ F ∧ (z h).2 ∈ F := by
    constructor <;> apply Subfield.subset_closure <;> apply mem_union_right <;> apply mem_biUnion.mpr <;> exact ⟨_,hh,by simp⟩
  have pin {p} (hp : p ∈ T.pins) : (A p).a∈F ∧ (A p).b∈F ∧ (B p).a∈F ∧ (B p).b∈F := by
    refine ⟨?_,?_,?_,?_⟩ <;> apply Subfield.subset_closure <;> apply mem_union_left <;> apply mem_biUnion.mpr <;> exact ⟨_,hp,by simp⟩
  have on {G : Profile k} {u : Point k} (ha : G.a∈F) (hb : G.b∈F) (hx : u.1∈F) (hy : u.2∈F) (read : G.On u) : (lift G).On (f u.1,f u.2) := by
    simp only [Profile.On,lift,Bar] at read ⊢; rw [fm ha,fm hb,fm hx,fm hy]; split at read <;> rename_i hg <;> simp only [hg,ite_true]
    · rw [← map_sub,← map_sub,← map_mul,← φ.map_one]; exact congrArg φ (Subtype.ext read)
    · rw [← map_mul,← map_add]; exact congrArg φ (Subtype.ext read)
  refine ⟨lift ∘ A,lift ∘ B,f ∘ V,fun h => (f (z h).1,f (z h).2),fun h hh => ?_,fun h hh g hg eq => inj hh hg (Prod.ext ?_ ?_)⟩
  · obtain ⟨a,b,c⟩ := r h hh; obtain ⟨hx,hy⟩ := site hh
    exact ⟨on (pin (T.pin_mem h hh 0)).1 (pin (T.pin_mem h hh 0)).2.1 hx hy a,on (pin (T.pin_mem h hh 1)).2.2.1 (pin (T.pin_mem h hh 1)).2.2.2 hx hy b,congrArg f c⟩
  · have e := congrArg Prod.fst eq; change f _=f _ at e; rw [fm (site hh).1,fm (site hg).1] at e; exact congrArg Subtype.val (φ.injective e)
  · have e := congrArg Prod.snd eq; change f _=f _ at e; rw [fm (site hh).2,fm (site hg).2] at e; exact congrArg Subtype.val (φ.injective e)

theorem occupied (H : Chart) {η : ℝ} (hη : 0<η) : ∃ K : ℝ, 0≤K ∧ ∀ {k : Type*} [Field k] [CharZero k] (T : Table)
    (A B : ℂ → Profile k) V z, Reads T A B V z → ((cells T z).card:ℝ) ≤ η*(size T)^2+K := by
  obtain ⟨K,hK,law⟩ := H η hη; refine ⟨K,hK,fun T A B V z r => ?_⟩
  obtain ⟨S,hs,hinj,hc⟩ := representatives T.sites z
  have b := law (T.restrict S hs) (charted_of_reads (T:=T.restrict S hs) (fun h hh => r h (hs hh)) hinj)
  change (S.card:ℝ) ≤ _ at b; rw [hc] at b
  exact b.trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (T.used_subset hs))) 2) hη.le) _)

/-- Uniform small-child bill at a fixed potential cap. The mark count in
one such child is ≤2t, and the number of children is charged via exactly one
old physical mark per occupied point. -/
theorem small_chart_cells (H : Chart) {t ε : ℝ} (ht : 0≤t) (he : 0<ε) : ∃ K : ℝ, 0≤K ∧ ∀ {k : Type*} [Field k] [CharZero k] (T : Table)
    (A B : ℂ → Profile k) V z, Reads T A B V z →
    (∑ u ∈ (cells T z).filter (fun u => (lists T (fiber T z u)).W≤t), ((fiber T z u).card:ℝ)) ≤ ε*(size T)^2+K := by
  obtain ⟨K,hK,occ⟩ := occupied H (div_pos he (show 0<2*t+1 by linarith))
  refine ⟨(2*t+1)*K,by positivity,fun T A B V z r => ?_⟩
  let U := (cells T z).filter (fun u => (lists T (fiber T z u)).W≤t)
  have q := sum_le_card_nsmul U (fun u => ((fiber T z u).card:ℝ)) (2*t) (fun u hu => (marks_le T (fiber_sub ..)).trans (mul_le_mul_of_nonneg_left (mem_filter.mp hu).2 (by norm_num)))
  rw [nsmul_eq_mul] at q
  have n : (U.card:ℝ)≤(cells T z).card := Nat.cast_le.mpr (card_filter_le ..)
  have h := mul_le_mul_of_nonneg_left (occ T A B V z r) (show 0≤2*t+1 by linarith)
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ (by linarith : 2*t+1≠0)] at h
  nlinarith only [q,h,mul_le_mul_of_nonneg_right n (show 0≤2*t by positivity),Nat.cast_nonneg (cells T z).card (α:=ℝ)]

/-- Dedicate *profile names*, not pins. Two distinct names on every mark suffice. -/
theorem separate {I : Type*} (S : Finset ℂ) (l r : ℂ → I) (ne : ∀ h ∈ S, l h ≠ r h) :
    ∃ R ⊆ S, S.card ≤ 4*R.card ∧ ∀ h ∈ R, ∀ g ∈ R, l h ≠ r g := by
  let U := S.image l ∪ S.image r; let M := (U:Set I); let C := (univ : Finset (M → Bool))
  let c (χ : M → Bool) (p : I) := if h : p ∈ U then χ ⟨p,h⟩ else false
  let R (χ : M → Bool) := S.filter (fun h => c χ (l h)=true ∧ c χ (r h)=false)
  obtain ⟨χ,_,mx⟩ := exists_max_image C (fun χ => (R χ).card) univ_nonempty
  let rel (h : ℂ) (χ : M → Bool) := c χ (l h)=true ∧ c χ (r h)=false
  have lo (h : ℂ) (hh : h∈S) : C.card ≤ 4*(C.bipartiteAbove rel h).card := by
    have hl : l h ∈ U := mem_union_left _ (mem_image_of_mem _ hh); have hr : r h ∈ U := mem_union_right _ (mem_image_of_mem _ hh)
    let a : M := ⟨_,hl⟩; let b : M := ⟨_,hr⟩; have ab : a≠b := fun e => ne h hh (congrArg Subtype.val e)
    let fix (χ : M → Bool) (i : M) := if i=a then true else if i=b then false else χ i
    let f (χ : M → Bool) := (fix χ,(χ a,χ b))
    let D := (C.bipartiteAbove rel h) ×ˢ (univ : Finset (Bool × Bool))
    have lands : Set.MapsTo f C D := fun χ _ => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by
      change c (fix χ) (l h)=true ∧ c (fix χ) (r h)=false
      simp only [c,dif_pos hl,dif_pos hr]; change fix χ a=true ∧ fix χ b=false; simp [fix,ab.symm]⟩,mem_univ _⟩
    have hi : Set.InjOn f C := by
      intro χ _ ψ _ e; funext i; by_cases ha : i=a
      · simpa [ha] using congrArg (fun z : (M → Bool) × Bool × Bool => z.2.1) e
      by_cases hb : i=b
      · simpa [hb] using congrArg (fun z : (M → Bool) × Bool × Bool => z.2.2) e
      simpa [f,fix,ha,hb] using congrFun (congrArg Prod.fst e) i
    simpa [D,mul_comm] using card_le_card_of_injOn f lands hi
  have total := sum_le_sum lo; rw [sum_const,nsmul_eq_mul,← mul_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at total
  have hi := sum_le_card_nsmul C _ _ mx
  refine ⟨R χ,filter_subset ..,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right (c:=C.card) _ (card_pos.mpr univ_nonempty); exact total.trans ((Nat.mul_le_mul_left 4 hi).trans_eq (by simp; ring))
  · intro h hh g hg eq; have a := (mem_filter.mp hh).2.1; have b := (mem_filter.mp hg).2.2; rw [eq,b] at a; contradiction

end
end PlaceOrder
