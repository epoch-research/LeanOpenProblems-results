import Submission.Proof.SecantZoomBase

/-! # Filtering marked differences into full transverse lists
Two strict scalar cuts suffice. The pivot for one cut is counted by ordered
wedges at B. This avoids sorting generic projections or dedicating shared
slope names. Equal scalar values within a role are harmless.
-/
namespace SecantZoom
noncomputable section
open Finset
open scoped Classical

def dir (z : ℂ) : ℂ := ‖z‖⁻¹ • z
@[simp] theorem dir_zero : dir 0 = 0 := by simp [dir]
theorem norm_dir {z : ℂ} (hz : z ≠ 0) : ‖dir z‖ = 1 := by simp [dir,hz]
theorem norm_dir_le (z : ℂ) : ‖dir z‖ ≤ 1 := by
  rcases eq_or_ne z 0 with rfl|hn
  · simp
  · exact (norm_dir hn).le
@[simp] theorem dir_neg (z : ℂ) : dir (-z) = -dir z := by simp [dir]
theorem dir_mul (z w : ℂ) : dir (z*w) = dir z*dir w := by simp [dir,Complex.real_smul]; ring

def κ : ℝ := 1/1000000

def Sector (l : Slopes) (L : Lists) : Prop := ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ a ∈ L.a, ∀ b ∈ L.b,
  l.s a ≠ l.t b ∧ ‖dir (l.s a-l.t b)-η‖ ≤ κ

theorem Sector.mono {l L K} (h : Sector l K) (hs : L.Sub K) : Sector l L := by
  obtain ⟨η,hu,h⟩ := h; exact ⟨η,hu,fun a ha b hb => h a (hs.1 ha) b (hs.2.1 hb)⟩

private def proj (η : ℂ) (sign : ℝ) (z : ℂ) := (κ/2)*(z*star η).re + sign*(z*star η).im
private theorem proj_sub (η z w : ℂ) (s : ℝ) : proj η s (z-w) = proj η s z - proj η s w := by simp [proj,sub_mul]; ring
private theorem rot {η : ℂ} (hu : ‖η‖ = 1) : η * star η = 1 := by simpa [Complex.normSq_eq_norm_sq,hu] using Complex.mul_conj η
private theorem cover : ∃ U : Finset ℂ, (∀ η ∈ U, ‖η‖ = 1) ∧ ∀ z : ℂ, z ≠ 0 → ∃ η ∈ U,
    0 < proj η 1 z ∧ 0 < proj η (-1) z := by
  let V (η : ℂ) := {z : ℂ | 0 < proj η 1 z} ∩ {z : ℂ | 0 < proj η (-1) z}
  let C := Metric.sphere (0:ℂ) 1
  have hu {z : ℂ} : z ∈ C ↔ ‖z‖ = 1 := by simp [C]
  have cont (η : ℂ) (s : ℝ) : Continuous (proj η s) := by unfold proj; fun_prop
  obtain ⟨U,hU,hf,hcover⟩ := (isCompact_sphere (0:ℂ) 1).elim_finite_subcover_image (b:=C) (c:=V)
    (fun η _ => (isOpen_lt continuous_const (cont η 1)).inter (isOpen_lt continuous_const (cont η (-1)))) (by
      intro z hz; apply Set.mem_iUnion₂.mpr; refine ⟨z,hz,?_⟩; change 0 < proj z 1 z ∧ 0 < proj z (-1) z; unfold proj; rw [rot (hu.mp hz)]; norm_num [κ])
  refine ⟨hf.toFinset,fun η h => hu.mp (hU (hf.mem_toFinset.mp h)),fun z hz => ?_⟩
  obtain ⟨η,hη,h1,h2⟩ := Set.mem_iUnion₂.mp (hcover (hu.mpr (norm_dir hz)))
  have e (s : ℝ) : proj η s (dir z) = ‖z‖⁻¹ * proj η s z := by simp [proj,dir,Complex.real_smul,mul_assoc]; ring
  change 0 < proj η 1 (dir z) at h1; change 0 < proj η (-1) (dir z) at h2
  rw [e] at h1 h2; exact ⟨η,hf.mem_toFinset.mpr hη,pos_of_mul_pos_right h1 (by positivity),pos_of_mul_pos_right h2 (by positivity)⟩

private theorem narrow {η z : ℂ} (hu : ‖η‖ = 1) (hp : 0 < proj η 1 z) (hm : 0 < proj η (-1) z) :
    z ≠ 0 ∧ ‖dir z-η‖ ≤ κ := by
  have hn : z ≠ 0 := by rintro rfl; simp [proj] at hp
  let w := dir z * star η
  have hw : ‖w‖ = 1 := by simp [w,norm_dir hn,hu]
  have e (s : ℝ) : proj η s (dir z) = ‖z‖⁻¹ * proj η s z := by simp [proj,dir,Complex.real_smul,mul_assoc]; ring
  have h1 := (e 1).symm ▸ mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hp
  have h2 := (e (-1)).symm ▸ mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hm
  change 0 < (κ/2)*w.re + 1*w.im at h1; change 0 < (κ/2)*w.re + (-1)*w.im at h2
  have ha : |w.im| ≤ (κ/2)*w.re := abs_le.mpr ⟨by linarith,by linarith⟩
  have kr : 0 < κ := by norm_num [κ]
  have hr : 0 ≤ w.re := by nlinarith [abs_nonneg w.im]
  have hr' := (le_abs_self _).trans (Complex.abs_re_le_norm w); rw [hw] at hr'
  have h3 := Complex.norm_le_abs_re_add_abs_im w; rw [hw,abs_of_nonneg hr] at h3
  have h4 := Complex.norm_le_abs_re_add_abs_im (w-1); simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero,abs_of_nonpos (sub_nonpos.mpr hr')] at h4
  have he : ‖dir z-η‖ = ‖w-1‖ := by rw [← rot hu, ← sub_mul,norm_mul,norm_star,hu,mul_one]
  exact ⟨hn,he.le.trans (by nlinarith [mul_le_mul_of_nonneg_left hr' kr.le])⟩

/-- A positive-density set of strict marked comparisons gives one separated
Cartesian product. Quantitative, with actual slotted pair-codegree two. -/
theorem scalar_cut (T : Table) {S : Finset ℂ} (hs : S ⊆ T.sites) (hne : S.Nonempty)
    (α β : ℂ → ℝ) (cmp : ∀ h ∈ S, β (T.w h 1) < α (T.w h 0)) :
    ∃ R ⊆ S, (S.card:ℝ)^2 ≤ 4*(role T S 1).card*(role T S 0).card*R.card ∧
      ∀ a ∈ role T R 0, ∀ b ∈ role T R 1, β b < α a := by
  let A := role T S 0; let B := role T S 1
  let H (b : ℂ) := S.filter (fun h => T.w h 1 = b)
  let P (p h : ℂ) := β (T.w h 1) < α p ∧ α p ≤ α (T.w h 0)
  let R p := S.filter (P p)
  have wedge (b : ℂ) : (H b).card^2 ≤ 4*∑ h ∈ H b, (A.filter (fun p => P p h)).card := by
    let G h := (H b).filter (fun g => α (T.w g 0) ≤ α (T.w h 0))
    have mg (h) (hh : h ∈ H b) : (G h).card ≤ (A.filter (fun p => P p h)).card * 2 := by
      let U := A.filter (fun p => P p h)
      have toU : Set.MapsTo (fun g => T.w g 0) (G h : Set ℂ) U := by
        intro g hg; obtain ⟨hg,hle⟩ := mem_filter.mp hg; obtain ⟨hgs,hgb⟩ := mem_filter.mp hg
        exact mem_filter.mpr ⟨role_mem _ hgs _,by simpa [P,(mem_filter.mp hh).2,← hgb] using And.intro (cmp g hgs) hle⟩
      rw [card_eq_sum_card_fiberwise toU]; apply (sum_le_sum (g := fun _ => 2) ?_).trans (by simp [U])
      intro p _; apply le_trans (card_le_card ?_) (pair_cap T hs (i:=0) (j:=1) (by decide) p b)
      intro g hg; obtain ⟨hg,e⟩ := mem_filter.mp hg; obtain ⟨hg,_⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨(mem_filter.mp hg).1,e,(mem_filter.mp hg).2⟩
    let f h g : ℕ := if α (T.w g 0) ≤ α (T.w h 0) then 1 else 0
    have two : (H b).card^2 ≤ ∑ h ∈ H b, ∑ g ∈ H b, (f h g + f g h) := by
      calc _ = ∑ _h ∈ H b, ∑ _g ∈ H b, (1:ℕ) := by simp [sq]
           _ ≤ _ := sum_le_sum fun h _ => sum_le_sum fun g _ => by dsimp [f]; split_ifs <;> first | decide | linarith
    simp_rw [sum_add_distrib] at two
    rw [sum_comm (f:=fun h g => f g h)] at two
    simp only [f,sum_boole] at two
    have q := sum_le_sum mg
    change (∑ h ∈ H b, (G h).card) ≤ _ at q
    change (H b).card^2 ≤ (∑ h ∈ H b, (G h).card) + (∑ h ∈ H b, (G h).card) at two
    rw [← sum_mul] at q; omega
  obtain ⟨p,hp,hmax⟩ := exists_max_image A (fun p => (R p).card) (hne.image _)
  refine ⟨R p,filter_subset ..,?_,?_⟩
  · have ht : Set.MapsTo (fun h => T.w h 1) (S:Set ℂ) B := fun _ hh => role_mem _ hh _
    have q := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℕ)) (fun b => (H b).card)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at q
    rw [← card_eq_sum_card_fiberwise ht] at q
    have w := sum_le_sum (s:=B) (fun b _ => wedge b)
    rw [← mul_sum,sum_fiberwise_of_maps_to ht] at w
    have eq : (∑ h ∈ S, (A.filter (fun p => P p h)).card) = ∑ r ∈ A, (R r).card := by
      calc _ = ∑ h ∈ S, ∑ p ∈ A, (if P p h then 1 else 0 : ℕ) := by apply sum_congr rfl; intro h _; exact (sum_boole (R:=ℕ) (fun p => P p h) A).symm
           _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro p _; exact sum_boole (R:=ℕ) (P p) S
    rw [eq] at w; have top := sum_le_card_nsmul A (fun r => (R r).card) _ hmax
    have bound := q.trans (Nat.mul_le_mul_left _ (w.trans (Nat.mul_le_mul_left 4 top)))
    exact_mod_cast (bound.trans_eq (by simp; ring))
  · intro a ha b hb; obtain ⟨h,hh,rfl⟩ := mem_image.mp ha; obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
    exact ((mem_filter.mp hg).2.1).trans_le (mem_filter.mp hh).2.2

/-- Positive density in a budget `n` yields a fixed positive density in one
full-list sector, independent of the template and of repeated slope values. -/
theorem sector_filter (d : ℝ) (hd : 0 < d) : ∃ e : ℝ, 0 < e ∧ ∀ (Z : Zoom) (n : ℕ),
    0 < n → Z.L.N ≤ n → d*n^2 ≤ Z.m → ∃ S ⊆ Z.T.sites, e*n^2 ≤ S.card ∧ Sector Z.l (lists Z.T S) := by
  obtain ⟨U,hU,hcover⟩ := cover
  have hu : U.Nonempty := let ⟨η,hη,_⟩ := hcover 1 one_ne_zero; ⟨η,hη⟩
  let f := d/U.card; let g := f^2/4
  have uc : (0:ℝ) < U.card := by exact_mod_cast hu.card_pos
  have fp : 0 < f := div_pos hd uc; have gp : 0 < g := by dsimp [g]; positivity
  refine ⟨g^2/4,by positivity,fun Z n hn hN hm => ?_⟩
  let T := Z.T; let l := Z.l; let z h := l.s (T.w h 0)-l.t (T.w h 1)
  let H η := T.sites.filter (fun h => 0 < proj η 1 (z h) ∧ 0 < proj η (-1) (z h))
  obtain ⟨η,hη,hmax⟩ := exists_max_image U (fun η => (H η).card) hu
  have sub : T.sites ⊆ U.biUnion H := by
    intro h hh; obtain ⟨i,hi,he⟩ := hcover (z h) (sub_ne_zero.mpr (Z.transverse h hh)); exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hh,he⟩⟩
  have cnt := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hmax))
  have cnt' : Z.m ≤ U.card * ((H η).card:ℝ) := by exact_mod_cast cnt
  have dn : f*n^2 ≤ (H η).card := by dsimp [f]; rw [div_mul_eq_mul_div,div_le_iff₀ uc]; linarith [hm.trans cnt']
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have nn {S : Finset ℂ} {e : ℝ} (h : e*n^2 ≤ S.card) (he : 0 < e) : S.Nonempty := card_pos.mp (by exact_mod_cast ((mul_pos he (sq_pos_of_pos np)).trans_le h))
  have cut {S : Finset ℂ} (hs : S ⊆ T.sites) {e : ℝ} (he : 0 < e) (hh : e*n^2 ≤ S.card) (k : ℝ)
      (hc0 : ∀ h ∈ S, 0 < proj η k (z h)) : ∃ R ⊆ S, e^2/4*n^2 ≤ R.card ∧
      ∀ a ∈ role T R 0, ∀ b ∈ role T R 1, 0 < proj η k (l.s a-l.t b) := by
    obtain ⟨R,hR,hc,hr⟩ := scalar_cut T hs (nn hh he) (proj η k ∘ l.s) (proj η k ∘ l.t) (fun h hh => sub_pos.mp (by simpa only [z,proj_sub,Function.comp_apply] using hc0 h hh))
    have ha : ((role T S 0).card:ℝ) ≤ n := by exact_mod_cast (card_le_card (lists_mono T hs).1).trans ((le_max_left ..).trans ((le_max_left ..).trans hN))
    have hb : ((role T S 1).card:ℝ) ≤ n := by exact_mod_cast (card_le_card (lists_mono T hs).2.1).trans ((le_max_right ..).trans ((le_max_left ..).trans hN))
    have h1 := pow_le_pow_left₀ (by positivity) hh 2
    have h2 : (S.card:ℝ)^2 ≤ 4*(n:ℝ)*n*R.card := by apply hc.trans; gcongr
    exact ⟨R,hR,le_of_mul_le_mul_right (a := (n:ℝ)^2) (by nlinarith only [h1,h2]) (sq_pos_of_pos np),fun a ha b hb => by rw [proj_sub]; exact sub_pos.mpr (hr a ha b hb)⟩
  obtain ⟨S,hS,hs,h1⟩ := cut (filter_subset .. : H η ⊆ _) fp dn 1 (fun _ hh => (mem_filter.mp hh).2.1)
  obtain ⟨R,hR,hr,h2⟩ := cut (hS.trans (filter_subset ..)) gp hs (-1) (fun _ hh => (mem_filter.mp (hS hh)).2.2)
  exact ⟨R,hR.trans (hS.trans (filter_subset ..)),hr,η,hU η hη,fun a ha b hb => by
    obtain ⟨ne,le⟩ := narrow (hU η hη) (h1 a (image_subset_image hR ha) b (image_subset_image hR hb)) (h2 a ha b hb)
    exact ⟨sub_ne_zero.mp ne,le⟩⟩
end
end SecantZoom
