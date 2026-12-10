import Submission.LocalAtlas

/-! # Incidence-weighted local arithmetic atlas

On a single certified local chart, all sites on one side of the mixed residue
mask lie in a proper *actual* subspace. Each mixed event thus contributes one
subspace hit. This argument only needs a local bound on the number of events
incident to any proper subspace, not a bound on the number of distinct sites
nor any pair-injectivity. It works in a discrete stationary chart where each
bounded window has finitely many true events. -/

namespace Erdos101.WeightedAtlas
open Finset
open scoped Classical
variable {j k D V W X E I C : Type*} [Field j] [Field k]
variable [AddCommGroup D] [Module j D] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem pull_proper (T : Finset X) (a : X → D) (v : X → V)
    (hspan : ∀ t ⊆ T, Submodule.span j (a '' (t : Set X)) = ⊤ → Submodule.span k (v '' (t : Set X)) = ⊤)
    (S : Submodule k V) (hS : S ≠ ⊤) :
    ∃ H : Submodule j D, H ≠ ⊤ ∧ ∀ x ∈ T, v x ∈ S → a x ∈ H := by
  classical
  let t := T.filter (fun x ↦ v x ∈ S)
  let H := Submodule.span j (a '' (t : Set X))
  refine ⟨H,?_,?_⟩
  · intro h; apply hS; apply top_unique
    rw [← hspan t (filter_subset _ _) h]; apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩; exact (mem_filter.mp hx).2
  · intro x hx hv; exact Submodule.subset_span ⟨x,mem_filter.mpr ⟨hx,hv⟩,rfl⟩

structure Certificate (j k D V W X : Type*) [Field j] [Field k] [AddCommGroup D] [Module j D]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (keep : X → Prop) where
  host : Finset X
  actual : X → D
  reduced : X → V
  G : V →ₗ[k] W
  h : W →ₗ[k] k
  nonzero : G ≠ 0
  mask : ∀ x ∈ host, G (reduced x) ≠ 0 → (keep x ↔ h (G (reduced x)) = 0)
  span : ∀ t ⊆ host, Submodule.span j (actual '' (t : Set X)) = ⊤ → Submodule.span k (reduced '' (t : Set X)) = ⊤

variable {keep : X → Prop}

theorem actual_dichotomy (ct : Certificate j k D V W X keep) :
    ∃ H : Submodule j D, H ≠ ⊤ ∧
      ((∀ x ∈ ct.host, keep x → ct.actual x ∈ H) ∨ (∀ x ∈ ct.host, ¬keep x → ct.actual x ∈ H)) := by
  obtain ⟨S,hs,hd⟩ := LocalAtlas.mask_dichotomy ct.host ct.reduced keep ct.G ct.h ct.nonzero ct.mask
  obtain ⟨H,hh,hSH⟩ := pull_proper ct.host ct.actual ct.reduced ct.span S hs
  exact ⟨H,hh,hd.imp (fun h x hx hk ↦ hSH x hx (h x hx hk)) (fun h x hx hk ↦ hSH x hx (h x hx hk))⟩

def mixed (p : I → E → X) (keep : X → Prop) (e : E) : Prop :=
  (∃ i, keep (p i e)) ∧ (∃ i, ¬keep (p i e))

theorem incidence_tile (ct : Certificate j k D V W X keep) (p : I → E → X) (F U : Finset E)
    (hF : F ⊆ U) (hhost : ∀ e ∈ F, ∀ i, p i e ∈ ct.host) (hh : ∀ e ∈ F, mixed p keep e) :
    ∃ H : Submodule j D, H ≠ ⊤ ∧ F.card ≤ (U.filter fun e ↦ ∃ i, ct.actual (p i e) ∈ H).card := by
  classical
  obtain ⟨H,hH,hd⟩ := actual_dichotomy ct
  refine ⟨H,hH,card_le_card fun e he ↦ mem_filter.mpr ⟨hF he,?_⟩⟩
  rcases hd with hi|ho
  · obtain ⟨i,hin⟩ := (hh e he).1
    exact ⟨i,hi _ (hhost e he i) hin⟩
  · obtain ⟨i,hout⟩ := (hh e he).2
    exact ⟨i,ho _ (hhost e he i) hout⟩

def Good (j k D V W : Type*) [Field j] [Field k] [AddCommGroup D] [Module j D]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (keep : X → Prop)
    (p : I → E → X) (U : Finset E) (A : ℕ) : Prop :=
  ∃ ct : Certificate j k D V W X keep, (∀ e ∈ U, ∀ i, p i e ∈ ct.host) ∧
    ∀ H : Submodule j D, H ≠ ⊤ → (U.filter fun e ↦ ∃ i, ct.actual (p i e) ∈ H).card ≤ A

theorem atlas_bound (F bad : Finset E) (tiles : Finset C) (tile : E → C) (window : E → Finset E)
    (p : I → E → X) (A : ℕ) (hcover : ∀ e ∈ F, tile e ∈ tiles)
    (hclose : ∀ e ∈ F, ∀ x ∈ F, tile x = tile e → x ∈ window e)
    (hm : ∀ e ∈ F, mixed p keep e) (hgood : ∀ e ∈ F, e ∉ bad → Good j k D V W keep p (window e) A) :
    F.card ≤ bad.card + tiles.card*A := by
  classical
  let U := F \ bad
  have hUF : U ⊆ F := sdiff_subset
  have hb : U.card ≤ tiles.card*A := by
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo tile (U : Set E) (tiles : Set C) from
      fun e he ↦ hcover e (hUF he))]
    apply sum_le_card_nsmul
    intro c hc
    let T := U.filter (fun x ↦ tile x=c)
    by_cases hne : T.Nonempty
    · obtain ⟨e,he⟩ := hne
      have heu : e∈U := (mem_filter.mp he).1
      obtain ⟨ct,hct,hocc⟩ := hgood _ (hUF heu) (mem_sdiff.mp heu).2
      have hTF : T ⊆ F := (filter_subset _ _).trans hUF
      have hW : T ⊆ window e := fun x hx ↦ hclose _ (hUF heu) _ (hTF hx) ((mem_filter.mp hx).2.trans (mem_filter.mp he).2.symm)
      obtain ⟨H,hh,hcard⟩ := incidence_tile ct p T (window e) hW (fun x hx ↦ hct x (hW hx)) (fun x hx ↦ hm x (hTF hx))
      exact hcard.trans (hocc H hh)
    · change T.card ≤ A; simp [not_nonempty_iff_eq_empty.mp hne]
  have heq := card_sdiff_add_card_inter F bad
  have hi := card_le_card (inter_subset_right (s₁:=F) (s₂:=bad))
  change (F \ bad).card ≤ _ at hb; omega


section Grid
abbrev Pt := ℤ × ℤ

def box (o : Pt) (R : ℕ) : Finset Pt := Icc (o.1-R) (o.1+R) ×ˢ Icc (o.2-R) (o.2+R)

def tile (R L : ℕ) (e : Pt) : ℕ × ℕ :=
  ((e.1+R).toNat/L,(e.2+R).toNat/L)

def tileSet (R L : ℕ) : Finset (ℕ × ℕ) := range (2*R/L+1) ×ˢ range (2*R/L+1)

lemma in_tileSet (R L : ℕ) {e : Pt} (he : e ∈ box 0 R) : tile R L e ∈ tileSet R L := by
  obtain ⟨h1,h2⟩ := mem_product.mp he
  obtain ⟨ha,hb⟩ := mem_Icc.mp h1; obtain ⟨hc,hd⟩ := mem_Icc.mp h2
  change (0:ℤ)-R ≤ _ at ha hc; change _ ≤ (0:ℤ)+R at hb hd
  apply mem_product.mpr; constructor <;> apply mem_range.mpr <;> apply Nat.lt_succ_of_le
  · exact Nat.div_le_div_right (by omega : (e.1 + R).toNat ≤ 2*R)
  · exact Nat.div_le_div_right (by omega : (e.2 + R).toNat ≤ 2*R)

lemma coord_close (R L : ℕ) (a b : ℤ) (hL : 0 < L) (ha : -(R:ℤ) ≤ a) (hb : -(R:ℤ) ≤ b)
    (h : (a+R).toNat/L=(b+R).toNat/L) : a-L ≤ b ∧ b ≤ a+L := by
  have eq1 := Nat.mod_add_div (a+R).toNat L
  have eq2 := Nat.mod_add_div (b+R).toNat L
  have r1 := Nat.mod_lt (a+R).toNat hL
  have r2 := Nat.mod_lt (b+R).toNat hL
  rw [h] at eq1; omega

lemma same_tile (R L : ℕ) (hL : 0 < L) {e x : Pt} (he : e ∈ box 0 R) (hx : x ∈ box 0 R)
    (h : tile R L x = tile R L e) : x ∈ box e L := by
  obtain ⟨he1,he2⟩ := mem_product.mp he
  obtain ⟨hx1,hx2⟩ := mem_product.mp hx
  have he1' : -(R:ℤ) ≤ e.1 := by simpa using (mem_Icc.mp he1).1
  have he2' : -(R:ℤ) ≤ e.2 := by simpa using (mem_Icc.mp he2).1
  have hx1' : -(R:ℤ) ≤ x.1 := by simpa using (mem_Icc.mp hx1).1
  have hx2' : -(R:ℤ) ≤ x.2 := by simpa using (mem_Icc.mp hx2).1
  exact mem_product.mpr ⟨mem_Icc.mpr (coord_close R L _ _ hL he1' hx1' (congrArg Prod.fst h.symm)),
    mem_Icc.mpr (coord_close R L _ _ hL he2' hx2' (congrArg Prod.snd h.symm))⟩

lemma tile_budget {R L : ℕ} (hL : L ≤ R) : (tileSet R L).card * L^2 ≤ 9*R^2 := by
  have hm := Nat.div_mul_le_self (2*R) L
  have hl : (2*R/L+1)*L ≤ 3*R := by rw [add_mul,one_mul]; omega
  simp only [tileSet,card_product,card_range]
  calc
    _ = ((2*R/L+1)*L)^2 := by ring
    _ ≤ (3*R)^2 := Nat.pow_le_pow_left hl 2
    _ = _ := by ring

theorem square_mixed (R L q a b A : ℕ) (F bad : Finset Pt) (active : Set Pt) (p : I → Pt → X)
    (hL : 0 < L) (hR : L ≤ R) (hF : F ⊆ box 0 R) (hact : ∀ e ∈ F, e ∈ active)
    (hm : ∀ e ∈ F, mixed p keep e)
    (hg : ∀ e ∈ F, e ∉ bad → Good j k D V W keep p ((box e L).filter (· ∈ active)) A)
    (hlocal : q*A ≤ a*L^2) (hbad : q*bad.card ≤ b*R^2) :
    q*F.card ≤ (b+9*a)*R^2 := by
  classical
  have h := atlas_bound F bad (tileSet R L) (tile R L) (fun e ↦ (box e L).filter (· ∈ active)) p A
    (fun e he ↦ in_tileSet R L (hF he)) (fun e he x hx ht ↦
      mem_filter.mpr ⟨same_tile R L hL (hF he) (hF hx) ht,hact x hx⟩) hm hg
  have h2 : q*((tileSet R L).card*A) ≤ 9*a*R^2 := calc
    _ = (tileSet R L).card*(q*A) := by ring
    _ ≤ (tileSet R L).card*(a*L^2) := Nat.mul_le_mul_left _ hlocal
    _ = a*((tileSet R L).card*L^2) := by ring
    _ ≤ a*(9*R^2) := Nat.mul_le_mul_left _ (tile_budget hR)
    _ = _ := by ring
  calc
    _ ≤ q*(bad.card + (tileSet R L).card*A) := Nat.mul_le_mul_left _ h
    _ ≤ b*R^2 + 9*a*R^2 := by rw [mul_add]; exact Nat.add_le_add hbad h2
    _ = _ := by ring
end Grid


noncomputable def weight [Fintype I] (U : Finset E) (p : I → E → X) (a : X → D)
    (S : Submodule j D) : ℕ := ∑ i, (U.filter (fun e ↦ a (p i e) ∈ S)).card

lemma touched_le_weight [Fintype I] (U : Finset E) (p : I → E → X) (a : X → D) (S : Submodule j D) :
    (U.filter (fun e ↦ ∃ i, a (p i e) ∈ S)).card ≤ weight U p a S := by
  classical
  let sel := fun i ↦ U.filter (fun e ↦ a (p i e) ∈ S)
  apply le_trans (b := (univ.biUnion sel).card) _ card_biUnion_le
  apply card_le_card; intro e he
  obtain ⟨he,i,hi⟩ := mem_filter.mp he
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨he,hi⟩⟩

def Sparse (q : ℕ) (bad : Set Pt) : Prop :=
  ∃ R₀, ∀ R ≥ R₀, q*((box 0 R).filter (· ∈ bad)).card ≤ R^2

section ManyPlaces
variable {Pl T : Type*} {κ V₀ W₀ : T → Type*}
variable [∀ c, Field (κ c)] [∀ c, AddCommGroup (V₀ c)] [∀ c, Module (κ c) (V₀ c)]
variable [∀ c, AddCommGroup (W₀ c)] [∀ c, Module (κ c) (W₀ c)]

theorem cofinite_rare [Fintype I] (place : T → Pl) (mask : T → X → Prop) (actual : X → D)
    (p : I → Pt → X) (active : Set Pt)
    (hWGP : ∀ q > 0, ∃ L > 0, ∃ bad : Set Pt, Sparse q bad ∧
      ∀ e ∈ active, e ∉ bad → ∀ S : Submodule j D, S ≠ ⊤ →
        q*weight ((box e L).filter (· ∈ active)) p actual S ≤ L^2)
    (hcharts : ∀ L q : ℕ, 0 < q → ∃ exc : Finset Pl, ∃ bad : Set Pt, Sparse q bad ∧
      ∀ c, place c ∉ exc → ∀ e ∈ active, e ∉ bad →
      ∃ ct : Certificate j (κ c) D (V₀ c) (W₀ c) X (mask c), ct.actual = actual ∧
        ∀ x ∈ (box e L).filter (· ∈ active), ∀ i, p i x ∈ ct.host) :
    ∀ q > 0, ∃ exc : Finset Pl, ∃ R₀, ∀ c, place c ∉ exc → ∀ R ≥ R₀,
      q*((box 0 R).filter (fun e ↦ e ∈ active ∧ mixed p (mask c) e)).card ≤ R^2 := by
  classical
  intro q hq
  let Q := 11*q
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨L,hL,bG,⟨RG,hRG⟩,hw⟩ := hWGP Q hQ
  obtain ⟨exc,bP,⟨RP,hRP⟩,hchart⟩ := hcharts L Q hQ
  refine ⟨exc,max L (max RG RP),?_⟩
  intro c hc R hRR
  have hLR : L ≤ R := (le_max_left ..).trans hRR
  have hGR : RG ≤ R := (le_max_left ..).trans ((le_max_right ..).trans hRR)
  have hPR : RP ≤ R := (le_max_right ..).trans ((le_max_right ..).trans hRR)
  let M := (box 0 R).filter (fun e ↦ e ∈ active ∧ mixed p (mask c) e)
  let bg := (box 0 R).filter (· ∈ bG)
  let bp := (box 0 R).filter (· ∈ bP)
  have hbad : Q*(bg∪bp).card ≤ 2*R^2 := calc
    _ ≤ Q*(bg.card+bp.card) := Nat.mul_le_mul_left _ (card_union_le _ _)
    _ ≤ _ := by rw [mul_add,two_mul]; exact Nat.add_le_add (hRG R hGR) (hRP R hPR)
  have hg (e : Pt) (he : e ∈ M) (hbad : e ∉ bg ∪ bp) :
      Good j (κ c) D (V₀ c) (W₀ c) (mask c) p ((box e L).filter (· ∈ active)) (L^2/Q) := by
    obtain ⟨heb,hea,_⟩ := mem_filter.mp he
    have heG : e ∉ bG := fun h ↦ hbad (mem_union_left bp (mem_filter.mpr ⟨heb,h⟩))
    have heP : e ∉ bP := fun h ↦ hbad (mem_union_right bg (mem_filter.mpr ⟨heb,h⟩))
    obtain ⟨ct,hact,hct⟩ := hchart c hc e hea heP
    refine ⟨ct,hct,fun S hs ↦ ?_⟩
    have hb : weight ((box e L).filter (· ∈ active)) p ct.actual S ≤ L^2/Q := by
      apply (Nat.le_div_iff_mul_le hQ).mpr
      rw [mul_comm,hact]; exact hw e hea heG S hs
    apply le_trans _ ((touched_le_weight ((box e L).filter (· ∈ active)) p ct.actual S).trans hb)
    exact card_le_card (@filter_congr_decidable _ _ _ _ _).le
  have h := square_mixed R L Q 1 2 (L^2/Q) M (bg ∪ bp) active p hL hLR
    (filter_subset _ _) (fun _ h ↦ (mem_filter.mp h).2.1) (fun _ h ↦ (mem_filter.mp h).2.2)
    hg (by rw [one_mul]; exact Nat.mul_div_le _ _) hbad
  change q*M.card ≤ R^2
  dsimp [Q] at h; nlinarith
end ManyPlaces

end Erdos101.WeightedAtlas
