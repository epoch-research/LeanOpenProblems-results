import Submission.MonotonePacking
import Submission.StaticTiles

/-!
# From genuine additive-tagged centers to literal-static-role motions

There are no sumset regularity or group-configuration assumptions. We transfer
the genuine centers of rank cells with disjoint moving rosters. Translation
tags of the *middle* roster may repeat arbitrarily. The outer tags may even
live in an unordered vector space over the rationals.
-/

noncomputable section
open Finset Filter
open Erdos104.StaticGerms Erdos104.MonotonePacking
namespace Erdos104.AdditiveStatic

/-- Finite projection along a linear functional. Thus complex additive tags,
or any characteristic-zero field, give actual rational ordered tag lists. -/
theorem separating {k V : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    (T : Finset V) : ∃ f : V →ₗ[k] k, Set.InjOn f (T:Set V) := by
  classical
  let P := (T ×ˢ T).filter (fun p ↦ p.1≠p.2)
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K:=k)
    (fun p : P ↦ p.val.1-p.val.2) (fun p ↦ sub_ne_zero.mpr (mem_filter.mp p.prop).2)
  refine ⟨f,fun x hx y hy eq ↦ ?_⟩
  by_contra hxy
  have hn := hf ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩
  exact hn (by simp only [map_sub,eq, sub_self])

namespace TileData
variable {R : Type*} [Field R] {n h : ℕ} (T : Tile R n h)

open Classical in
def f (r : Fin 3) (e : Pt R) := if he : e∈T.centers then T.flag ⟨e,he⟩ r else 0

lemma f_eq {e : Pt R} (he : e∈T.centers) (r : Fin 3) : f T r e=T.flag ⟨e,he⟩ r := dif_pos he
lemma f_mem {e : Pt R} (he : e∈T.centers) (r : Fin 3) : f T r e∈T.pts r := (f_eq T he r).symm ▸ T.onRoster _ r

open Classical in
/-- Pair-caps on *actual centers*, on any pair of the three roster slots. -/
def Cap (d : ℕ) := ∀ r s : Fin 3, r ≠ s → ∀ x y : Pt R,
  (T.centers.filter (fun e ↦ f T r e=x ∧ f T s e=y)).card ≤ d

private lemma cap_key {V W : Type*} [DecidableEq V] [DecidableEq W] {d : ℕ} (hd : Cap T d)
    {r s : Fin 3} (hrs : r≠s) (u : Pt R → V) (v : Pt R → W)
    (hu : Set.InjOn u ↑(T.pts r)) (hv : Set.InjOn v ↑(T.pts s)) (x : V) (y : W) :
    (T.centers.filter (fun e ↦ u (f T r e)=x ∧ v (f T s e)=y)).card ≤ d := by
  classical
  let Q := T.centers.filter (fun e ↦ u (f T r e)=x ∧ v (f T s e)=y)
  rcases Q.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · change Q.card ≤ _; simp [he]
  obtain ⟨hp₀,h₁,h₂⟩ := mem_filter.mp hp
  apply (card_le_card (t:=T.centers.filter (fun e ↦ f T r e=f T r p ∧ f T s e=f T s p)) ?_).trans (hd r s hrs _ _)
  intro e he; obtain ⟨hm,he₁,he₂⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hm,hu (f_mem T hm _) (f_mem T hp₀ _) (he₁.trans h₁.symm),
    hv (f_mem T hm _) (f_mem T hp₀ _) (he₂.trans h₂.symm)⟩

/-- Restriction admits a full static roster, including presently unmarked
members, to keep it literally identical in different copies. -/
def subTile {k l : ℕ} (S : Fin 3 → Finset (Pt R)) (M : Finset (Pt R)) (hM : M ⊆ T.centers)
    (hS : ∀ r, S r ⊆ T.pts r) (hF : ∀ e ∈ M, ∀ r, f T r e ∈ S r)
    (hk : ∀ r, (S r).card ≤ k) (hl : M.card ≤ l) : Tile R k l where
  pts := S
  centers := M
  flag q r := f T r q.val
  onRoster q := hF q q.prop
  onUnit q r := by simpa only [f_eq T (hM q.prop)] using T.onUnit ⟨q,hM q.prop⟩ r
  separate r t p hr ht := T.separate r t p (hS _ hr) (hS _ ht)
  width := hk
  height := hl

end TileData

open TileData

private def band {X V : Type*} [LinearOrder V] (A : Finset X) (u : X → V) (k i : ℕ) :=
  A.filter (fun x ↦ rank (A.image u) (u x)/k=i)

private lemma band_card {X V : Type*} [LinearOrder V] (A : Finset X) (u : X → V) (k i : ℕ) (hk : 0<k)
    (hu : Set.InjOn u (A:Set X)) : (band A u k i).card ≤ k := by
  classical
  apply (card_le_card_of_injOn (s:=band A u k i) (t:=window k i) (fun x ↦ rank (A.image u) (u x)) ?_ ?_).trans (window_card ..)
  · intro x hx; exact mem_window hk (mem_filter.mp hx).2
  intro x hx y hy eq; obtain ⟨hx,_⟩ := mem_filter.mp hx; obtain ⟨hy,_⟩ := mem_filter.mp hy
  exact hu hx hy ((rank_strictMonoOn (A.image u)).injOn (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) eq)

private lemma cell_cap {R : Type*} [Field R] {n h d : ℕ} (T : Tile R n h) (P Q M : Finset (Pt R))
    (hM : M ⊆ T.centers) (hm : ∀ e ∈ M, f T 0 e∈P ∧ f T 2 e∈Q) (hd : Cap T d) :
    M.card ≤ d * (P.card * Q.card) := by
  classical
  let v e := (f T 0 e,f T 2 e)
  calc
    _ ≤ d*(M.image v).card := card_le_mul_card_image M d (by
      intro b _; apply (card_le_card (filter_subset_filter _ hM)).trans
      simpa only [v,Prod.ext_iff] using hd 0 2 (by decide) b.1 b.2)
    _ ≤ d*(P ×ˢ Q).card := by gcongr; intro p hp; obtain ⟨e,he,rfl⟩ := mem_image.mp hp; exact mem_product.mpr (hm _ he)
    _ = _ := by rw [card_product]

/-- A batch of small tiles at one *literal* common static roster. -/
structure Batch (R : Type*) [Field R] (w h : ℕ) where
  ids : Finset ℕ
  model : ids → Tile R w h
  common : ∀ i j, (model i).pts 2=(model j).pts 2
  apart : ∀ i j, i≠j → ∀ r, r≠2 → Disjoint ((model i).pts r) ((model j).pts r)

/-- Width and counting constants shared with the static-sparse quota. -/
def widthFactor (D d : ℕ) := 1+32*D*d
def cost (D d k : ℕ) := 4*D*d*k*((32*D*d*k)*(d*k)+1)

/-- Finite additive-chart packing on actual marked unit circles. Duplicate
translation labels cause no loss. -/
theorem tiles {R Γ : Type*} [Field R] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {n h D d k : ℕ} (T : Tile R n h) (x y z : Pt R → Γ) (hk : 0<k) (hkn : k≤n)
    (hden : n^2≤D*T.centers.card) (hd : Cap T d)
    (hx : Set.InjOn x ↑(T.pts 0)) (hz : Set.InjOn z ↑(T.pts 2))
    (hadd : ∀ e : T.centers, x (T.flag e 0)+y (T.flag e 1)=z (T.flag e 2)) :
    ∃ B : Batch R (widthFactor D d*k) (d*k^2), n ≤ cost D d k * B.ids.card ∧
      ∀ i, k^2 ≤ 16*D*(B.model i).centers.card ∧ (B.model i).centers ⊆ T.centers ∧
        ∀ e : (B.model i).centers, ∀ r, (B.model i).flag e r = f T r e := by
  classical
  let pos := rankPair ((T.pts 0).image x) ((T.pts 2).image z) (fun e ↦ x (f T 0 e)) (fun e ↦ z (f T 2 e))
  obtain ⟨j,_,U,_,hU,hdens,hdis⟩ := additive_blocks T.centers ((T.pts 0).image x) (T.pts 1) ((T.pts 2).image z)
    (fun e ↦ x (f T 0 e)) (f T 1) (fun e ↦ z (f T 2 e)) y hk hkn hden
    (card_image_le.trans (T.width _)) (T.width _) (card_image_le.trans (T.width _))
    (fun e he ↦ ⟨mem_image_of_mem _ (f_mem T he _),f_mem T he _,mem_image_of_mem _ (f_mem T he _)⟩)
    (cap_key T hd (by decide : (0:Fin 3)≠2) x z hx hz)
    (cap_key T hd (by decide : (1:Fin 3)≠2) id z (fun _ _ _ _ h ↦ h) hz)
    (fun e he ↦ by simpa only [f_eq T he] using hadd ⟨e,he⟩)
  let q i := tile T.centers pos k i j
  let L i := band (T.pts 0) x k i
  let P i := (q i).image (f T 1)
  let Z := band (T.pts 2) z k j
  have caps i : (L i).card ≤ k := band_card _ _ _ _ hk hx
  have capz : Z.card ≤ k := band_card _ _ _ _ hk hz
  have hmem i e (he : e ∈ q i) : f T 0 e∈L i ∧ f T 2 e∈Z := by
    obtain ⟨hm,eq⟩ := mem_filter.mp he
    exact ⟨mem_filter.mpr ⟨f_mem T hm _,congrArg Prod.fst eq⟩,
      mem_filter.mpr ⟨f_mem T hm _,congrArg Prod.snd eq⟩⟩
  have nh (i : U) : (q i.val).card ≤ d*k^2 := calc
    _ ≤ d*((L i.val).card*Z.card) := cell_cap T _ _ _ (filter_subset ..) (hmem _) hd
    _ ≤ d*(k*k) := by gcongr; exact caps _
    _ = _ := by ring
  let rows (i : U) : Fin 3 → Finset (Pt R) := ![L i.val,P i.val,Z]
  have sub (i : U) (r : Fin 3) : rows i r ⊆ T.pts r := by
    fin_cases r
    · exact filter_subset ..
    · intro p hp; obtain ⟨e,he,rfl⟩ := mem_image.mp hp; exact f_mem T (mem_filter.mp he).1 _
    · exact filter_subset ..
  have inside (i : U) (e) (he : e ∈ q i.val) (r : Fin 3) : f T r e ∈ rows i r := by
    fin_cases r
    · exact (hmem _ e he).1
    · exact mem_image_of_mem _ he
    · exact (hmem _ e he).2
  have wk : k ≤ widthFactor D d*k := by simp only [widthFactor,add_mul,one_mul]; omega
  have wid (i : U) (r : Fin 3) : (rows i r).card ≤ widthFactor D d*k := by
    fin_cases r
    · exact (caps _).trans wk
    · exact (hdens i.val i.prop).2.trans (show 32*D*d*k≤widthFactor D d*k by simp only [widthFactor,add_mul,one_mul]; omega)
    · exact capz.trans wk
  let tileAt (i : U) := subTile T (rows i) (q i) (filter_subset ..) (sub i) (inside i) (wid i) (nh i)
  refine ⟨⟨U,tileAt,fun _ _ ↦ rfl,?_⟩,hU,fun i ↦ ⟨(hdens _ i.prop).1,filter_subset ..,fun _ _ ↦ rfl⟩⟩
  intro i t hne r hr
  fin_cases r
  · apply disjoint_left.mpr; intro p hp hp'
    exact hne (Subtype.ext ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hp').2))
  · exact hdis i i.prop t t.prop (fun e ↦ hne (Subtype.ext e))
  · exact (hr rfl).elim

/-- Genuine additive tags: only the two ordered outer rolsters have injective
tags. There is no assumption on the set of all formal triples satisfying the
additive relation. -/
structure Tags {R : Type*} [Field R] {n h : ℕ} (T : Tile R n h) (Γ : Type*) [Add Γ] where
  x : Pt R → Γ
  y : Pt R → Γ
  z : Pt R → Γ
  injX : Set.InjOn x ↑(T.pts 0)
  injZ : Set.InjOn z ↑(T.pts 2)
  add : ∀ e : T.centers, x (T.flag e 0)+y (T.flag e 1)=z (T.flag e 2)

/-- Simultaneous separation and projection of just the outer tag lists. -/
theorem Tags.project {R Γ k : Type*} [Field R] [Field k] [Infinite k] [AddCommGroup Γ] [Module k Γ]
    {n h : ℕ} {T : Tile R n h} (g : Tags T Γ) : Nonempty (Tags T k) := by
  classical
  obtain ⟨L,hL⟩ := separating (k:=k) ((T.pts 0).image g.x ∪ (T.pts 2).image g.z)
  refine ⟨L ∘ g.x,L ∘ g.y,L ∘ g.z,fun p hp q hq h ↦ g.injX hp hq ?_,
    fun p hp q hq h ↦ g.injZ hp hq ?_,fun e ↦ ?_⟩
  · exact hL (mem_union_left _ (mem_image_of_mem _ hp)) (mem_union_left _ (mem_image_of_mem _ hq)) h
  · exact hL (mem_union_right _ (mem_image_of_mem _ hp)) (mem_union_right _ (mem_image_of_mem _ hq)) h
  · dsimp; rw [← map_add,g.add]

/-- If unbounded positive-density actual planar families with additive tags
exist, then for EVERY fixed target scale `k` there is a dense original subtile
with a realization over the SAME literal-static field pair. No lower bound on
common static roster sizes or the number of possible incidence graphs is an
extra hypothesis. The ambient ordered tag group may vary with the configuration. -/
theorem static_tiles {R I : Type*} [Field R] (n h : I → ℕ) (T : (i:I) → Tile R (n i) (h i))
    {Γ : I → Type*} [∀ i, AddCommGroup (Γ i)] [∀ i, LinearOrder (Γ i)] [∀ i, IsOrderedAddMonoid (Γ i)]
    (g : (i:I) → Tags (T i) (Γ i)) {D d : ℕ}
    (hun : ∀ m : ℕ, ∃ i, m ≤ n i) (hden : ∀ i, (n i)^2 ≤ D*(T i).centers.card) (hd : ∀ i, Cap (T i) d)
    {k : ℕ} (hk : 0<k) :
    ∃ i, ∃ Q : Tile R (widthFactor D d*k) (d*k^2), k^2 ≤ 16*D*Q.centers.card ∧ Q.centers ⊆ (T i).centers ∧
      (∀ e : Q.centers, ∀ r, Q.flag e r = f (T i) r e) ∧ Nonempty (Q.Realization (Scalar R) 2) := by
  classical
  let J := {i : I // k ≤ n i}
  have H (j : J) := tiles (T j.val) (g j.val).x (g j.val).y (g j.val).z hk j.prop
    (hden j.val) (hd j.val) (g j.val).injX (g j.val).injZ (g j.val).add
  choose B count good using H
  have huge (m : ℕ) : ∃ j : J, m ≤ (univ : Finset (B j).ids).card := by
    obtain ⟨i,hi⟩ := hun (max k (cost D d k*m+1))
    let j : J := ⟨i,(le_max_left ..).trans hi⟩
    refine ⟨j,?_⟩
    simp only [card_univ,Fintype.card_coe]
    by_contra! small
    have hl := (count j).trans (Nat.mul_le_mul_left _ small.le)
    change n i ≤ cost D d k*m at hl
    have hbad : cost D d k*m+1 ≤ n i := (le_max_right ..).trans hi
    omega
  obtain ⟨j,b,_,hb⟩ := actual_tiles (fun j : J ↦ (univ : Finset (B j).ids)) (fun j ↦ (B j).model) 2 huge
    (fun j b _ b' _ ↦ (B j).common b b') (fun j b _ b' _ ↦ (B j).apart b b')
  obtain ⟨h₁,h₂,h₃⟩ := good j b
  exact ⟨j.val,(B j).model b,h₁,h₂,h₃,hb⟩

/-- A `little-o`-shaped static-role quota. It is external geometric content,
not a property assumed of an arbitrary incidence array. Here it is imposed
only on actual tripartite planar tiles possessing the specified motion. -/
def StaticQuota (R : Type*) [Field R] :=
  ∀ T : ℕ, ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ h : ℕ, ∀ Q : Tile R w h, Nonempty (Q.Realization (Scalar R) 2) →
    T*Q.centers.card ≤ w^2

/-- Uniform exclusion of a dense additive-tagged family from the single literal
static-role obstruction. The quantitative normalization is `n^2` with `n` a
common roster bound. -/
theorem density_bound {R I : Type*} [Field R] (HQ : StaticQuota R) (n h : I → ℕ)
    (T : (i:I) → Tile R (n i) (h i)) {Γ : I → Type*} [∀ i, AddCommGroup (Γ i)]
    [∀ i, LinearOrder (Γ i)] [∀ i, IsOrderedAddMonoid (Γ i)] (g : (i:I) → Tags (T i) (Γ i))
    {d : ℕ} (hd : ∀ i, Cap (T i) d) (D : ℕ) :
    ∃ N : ℕ, ∀ i, N ≤ n i → D*(T i).centers.card < (n i)^2 := by
  by_contra! H
  let J := {i:I // (n i)^2 ≤ D*(T i).centers.card}
  have HJ m : ∃ j : J, m ≤ n j.val := by
    obtain ⟨i,hi,hden⟩ := H m; exact ⟨⟨i,hden⟩,hi⟩
  let W := widthFactor D d
  obtain ⟨N,hN⟩ := HQ (16*D*(W^2+1))
  let k := N+1
  obtain ⟨_,Q,hq,_,_,hm⟩ := static_tiles (fun j : J ↦ n j.val) (fun j : J ↦ h j.val)
    (fun j ↦ T j.val) (fun j ↦ g j.val) HJ (fun j ↦ j.prop) (fun j ↦ hd j.val) (k:=k) (by dsimp [k]; omega)
  have hk : k ≤ W*k := by simp only [W,widthFactor,add_mul,one_mul]; omega
  have upper := hN (W*k) ((Nat.le_succ _).trans hk) (d*k^2) Q hm
  have hh := Nat.mul_le_mul_left (W^2+1) hq
  have hz : k^2 ≤ 0 := by nlinarith only [hh,upper]
  have pos : 0<k^2 := by dsimp [k]; positivity
  omega

open Asymptotics in
/-- Final filter formulation for additive tags in arbitrary **unordered**
rational vector spaces. `R=ℝ` gives exactly the actual-static-role no-go over
`ℝ* ⊂ ℝ**` as the sole geometric input, plus bounded pair multiplicities. -/
theorem marks_isLittleO {R I : Type*} [Field R] (HQ : StaticQuota R) (l : Filter I) (n h : I → ℕ)
    (T : (i:I) → Tile R (n i) (h i)) {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (g : (i:I) → Tags (T i) (V i)) {d : ℕ} (hd : ∀ i, Cap (T i) d) (hn : Tendsto n l atTop) :
    (fun i ↦ ((T i).centers.card:ℝ)) =o[l] (fun i ↦ (n i:ℝ)^2) := by
  classical
  let f (i:I) := Classical.choice (Tags.project (k:=ℚ) (g i))
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨D,hD⟩ := exists_nat_gt (1/ε)
  obtain ⟨N,hN⟩ := density_bound HQ n h T f hd D
  filter_upwards [hn.eventually_ge_atTop N] with i hi
  have hnat := (hN i hi).le
  have hr : (D:ℝ)*(T i).centers.card ≤ (n i:ℝ)^2 := by exact_mod_cast hnat
  have hle : 1≤ (D:ℝ)*ε := (div_lt_iff₀ hε).mp hD |>.le
  dsimp; rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  calc
    _ ≤ (1:ℝ)*(T i).centers.card := by simp
    _ ≤ ((D:ℝ)*ε)*(T i).centers.card := by gcongr
    _ = ε*((D:ℝ)*(T i).centers.card) := by ring
    _ ≤ _ := by gcongr

end Erdos104.AdditiveStatic
end
