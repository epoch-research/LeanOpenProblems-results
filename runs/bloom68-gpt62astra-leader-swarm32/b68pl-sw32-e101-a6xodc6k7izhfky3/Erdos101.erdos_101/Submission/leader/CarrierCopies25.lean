import Submission.WindowRealAdapter25

/-! A complex parallel-family drawing on a dense subpattern can be used as an
auxiliary drawing without recoding the primary real labels or original mark
indices. All selected copies retain the same primary static and red sites. -/

open Finset OrderedLayer20
open scoped Classical

namespace Erdos101.Multicopy25
open Blocks25

/-- A secondary drawing need only reflect coincidences within the finite active
catalogues. Window extraction never changes a marked-event identifier. -/
theorem Windows.pullback {θ α η θ' α' : Type*} {C D m : ℕ}
    (P : Finset θ) (V : Finset α) (E : Finset η) (t : η → θ) (f : η → Fin 3 → α)
    (x : θ → θ') (y : α → α') (hx : Set.InjOn x (↑P)) (hy : Set.InjOn y (↑V))
    (hm : ∀e∈E,t e∈P)
    (h : Windows C D m (P.image x) (V.image y) E (fun e => x (t e)) (fun e j => y (f e j))) :
    Windows C D m P V E t f := by
  classical
  intro k hk hs
  have hp := card_image_of_injOn hx
  have hv := card_image_of_injOn hy
  obtain ⟨Z,S,R,u,v,w,hz,hkz,hS,hmass,hcomp,huv,hvw,huw,hact,htrans⟩ :=
    h k hk (hp.symm ▸ hs)
  let Z' := P.filter (fun p => x p ∈ Z)
  have hzsub : Z' ⊆ P := filter_subset _ _
  have hzx : Z'.image x = Z := by
    ext z
    constructor
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hp).2
    · intro he
      obtain ⟨p,hp,hh⟩ := mem_image.mp (hz he)
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hh ▸ he⟩,hh⟩
  let rel (a b : α) := R (y a) (y b)
  have hc : (comps V rel).card ≤ (comps (V.image y) R).card := by
    refine card_le_card_of_injOn (fun q : α × α => (y q.1,y q.2)) ?_ ?_
    · intro q hq
      obtain ⟨hprod,hr⟩ := mem_filter.mp hq
      obtain ⟨h1,h2⟩ := mem_product.mp hprod
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ h1,mem_image_of_mem _ h2⟩,hr⟩
    · intro q hq l hl he
      obtain ⟨hq1,hq2⟩ := mem_product.mp (mem_filter.mp hq).1
      obtain ⟨hl1,hl2⟩ := mem_product.mp (mem_filter.mp hl).1
      exact Prod.ext (hy hq1 hl1 (congrArg Prod.fst he)) (hy hq2 hl2 (congrArg Prod.snd he))
  refine ⟨Z',S,rel,u,v,w,hzsub,?_,hS,hmass,?_,huv,hvw,huw,?_,fun _ _ _ => htrans _ _ _⟩
  · rw [←card_image_of_injOn (Set.InjOn.mono (show (↑Z' : Set θ) ⊆ ↑P from hzsub) hx),hzx,hkz]
  · rw [hp,hv] at hcomp
    exact (Nat.mul_le_mul_left _ hc).trans hcomp
  · intro e he
    obtain ⟨hx,h1,h2⟩ := hact e he
    exact ⟨mem_filter.mpr ⟨hm e (hS he),hx⟩,h1,h2⟩

end Erdos101.Multicopy25

namespace Erdos101.Multicopy25
open Blocks25 ComplexOrder25

private theorem chain3 {α : Type*} (R : α → α → Prop) (f : Fin 3 → α)
    (h : ∀ i j, i ≠ j → R (f i) (f j) ∨ R (f j) (f i)) :
    ∃ u v w : Fin 3, u≠v ∧ v≠w ∧ u≠w ∧ R (f u) (f v) ∧ R (f v) (f w) := by
  rcases h 0 1 (by decide) with h01|h10 <;> rcases h 1 2 (by decide) with h12|h21
  · exact ⟨0,1,2,by decide,by decide,by decide,h01,h12⟩
  · rcases h 0 2 (by decide) with h02|h20
    · exact ⟨0,2,1,by decide,by decide,by decide,h02,h21⟩
    · exact ⟨2,0,1,by decide,by decide,by decide,h20,h01⟩
  · rcases h 0 2 (by decide) with h02|h20
    · exact ⟨1,0,2,by decide,by decide,by decide,h10,h02⟩
    · exact ⟨1,2,0,by decide,by decide,by decide,h12,h20⟩
  · exact ⟨2,1,0,by decide,by decide,by decide,h21,h10⟩

/-- Weighted-conflict extension: the complex secondary red lines may coincide
on arbitrary subsets of the primary labels, provided the three red lines at
EACH MARK are distinct. All conflicts are charged WITH label multiplicity. -/
theorem labelled_windows : ∃ C D : ℕ, ∀ {θ α η : Type*} (P : Finset θ) (V : Finset α)
    (E : Finset η) (t : η → θ) (f : η → Fin 3 → α) (x : θ → ℂ) (y : α → Line) {m : ℕ},
    1 ≤ m → Set.InjOn x (↑P) → (∀ p∈P,m ≤ deg E t p) →
    (∀e∈E, Function.Injective (fun i => y (f e i))) →
    (∀e∈E,∀i j, (y (f e i)).eval (x (t e)) = (y (f e j)).eval (x (t e))) →
    Windows C D m P V E t f := by
  classical
  obtain ⟨J,hJ,M,hM,control⟩ := chains (Fin 3)
  obtain ⟨D,hD⟩ := AnnPack25.complex_good_annulus (one_le_pow₀ hJ (n:=4))
  let K := Fin 3 × Fin 3 × Fin 3
  let tags : Finset ((ℂ × ℂ) × K) := M ×ˢ Finset.univ
  refine ⟨tags.card,D,?_⟩
  intro θ α η P V E t f x y m hm hi hdeg hf hev k hk hP
  let cross (q : α × α) := (y q.1).cross (y q.2)
  let X := P.image x
  have hX : X.card=P.card := card_image_of_injOn hi
  obtain ⟨a,hai,hbig,hcost⟩ := hD (V ×ˢ V) cross X hk (hX.symm ▸ hP)
  obtain ⟨H,hH,hK⟩ := exists_subset_card_eq hbig
  have hHX : H ⊆ X := hH.trans (filter_subset _ _)
  let Z := P.filter (fun p => x p∈H)
  have hz : Z ⊆ P := filter_subset _ _
  have him : Z.image x=H := by
    ext z
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hp).2
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (hHX h)
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,h⟩,rfl⟩
  have hZ : Z.card=k := by
    rw [←card_image_of_injOn (Set.InjOn.mono (show (↑Z : Set θ) ⊆ ↑P from hz) hi),him,hK]
  let T := E.filter (fun e => t e∈Z)
  have hmass : k*m ≤ T.card := by
    calc k*m = ∑ _z∈Z,m := by simp [hZ]
         _ ≤ ∑ z∈Z,deg E t z := sum_le_sum fun z hz' => hdeg z (hz hz')
         _ = _ := sum_card_fiberwise_eq_card_filter E Z t
  have hne : T.Nonempty := card_pos.mp (by nlinarith)
  have onring (p) (hp : p∈Z) : a.inner ≤ dist (x p) a.center ∧ dist (x p) a.center ≤ a.outer := by
    simpa only [AnnPack25.Ring.region,Set.mem_ofPred_eq,one_mul] using
      (mem_filter.mp (hH (mem_filter.mp hp).2)).2
  let R (p) (b c : α) := rel J p a.center a.inner a.outer (y b) (y c)
  let elig (e : η) (j : (ℂ × ℂ) × K) := j.2.1 ≠ j.2.2.1 ∧ j.2.2.1 ≠ j.2.2.2 ∧ j.2.1 ≠ j.2.2.2 ∧
    R j.1 (f e j.2.1) (f e j.2.2.1) ∧ R j.1 (f e j.2.2.1) (f e j.2.2.2)
  have colour (e) (he : e∈T) : ∃ j∈tags, elig e j := by
    obtain ⟨hE,ht⟩ := mem_filter.mp he
    obtain ⟨hl,hh⟩ := onring _ ht
    obtain ⟨p,hp,htest⟩ := control a.center (x (t e)) a.inner a.outer (fun i => y (f e i))
      (hf e hE) (hev e hE) hai hl hh
    obtain ⟨u,v,w,hs⟩ := chain3 (R p) (f e) htest
    exact ⟨(p,u,v,w),mem_product.mpr ⟨hp,mem_univ _⟩,hs⟩
  let colors (j) := T.filter (fun e => elig e j)
  obtain ⟨e,he⟩ := hne
  obtain ⟨j₀,hj₀,-⟩ := colour e he
  obtain ⟨j,hj,hmax⟩ := exists_max_image tags (fun j => (colors j).card) ⟨j₀,hj₀⟩
  have hin : T ⊆ tags.biUnion colors := by
    intro e he
    obtain ⟨c,hc,ha⟩ := colour e he
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨he,ha⟩⟩
  have hT : T.card ≤ tags.card*(colors j).card := by
    calc T.card ≤ _ := card_le_card hin
         _ ≤ _ := card_biUnion_le
         _ ≤ ∑ _c∈tags,(colors j).card := sum_le_sum fun c hc => hmax c hc
         _ = _ := by simp
  have hnj : (colors j).Nonempty := by
    apply card_pos.mp
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    rw [hz,mul_zero] at hT
    exact (card_pos.mpr ⟨e,he⟩).not_ge hT
  obtain ⟨e',he'⟩ := hnj
  have hg := (mem_filter.mp he').2
  change elig e' j at hg
  have hp := hM j.1 (mem_product.mp hj).1
  have haR := (dist_nonneg (x:=x (t e)) (y:=a.center)).trans (onring _ (mem_filter.mp he).2).2
  have hc : (comps V (R j.1)).card ≤ AnnPack25.load (V ×ˢ V) cross a (J^4) := by
    apply card_le_card
    intro q hq
    obtain ⟨hq,hrel⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq,cross_in_region hJ hp hai haR hrel⟩
  refine ⟨Z,colors j,R j.1,j.2.1,j.2.2.1,j.2.2.2,hz,hZ,
    (filter_subset _ _).trans (filter_subset _ _),hmass.trans hT,(Nat.mul_le_mul_left _ hc).trans ?_,
    hg.1,hg.2.1,hg.2.2.1,?_,fun _ _ _ => rel_trans⟩
  · simpa only [hX,card_product,pow_two] using hcost
  · intro e he
    obtain ⟨ht,hh⟩ := mem_filter.mp he
    change elig e j at hh
    exact ⟨(mem_filter.mp ht).2,hh.2.2.2⟩

end Erdos101.Multicopy25

#print axioms Erdos101.Multicopy25.Windows.pullback
#print axioms Erdos101.Multicopy25.labelled_windows

namespace Erdos101.Multicopy25
open Blocks25 ComplexOrder25

/-- Primary moving labels parametrize secondary affine lines. They need not be
injective on the ambient catalogue; no faithfulness is inferred from this
structure. At a marked event, all three moving rows and the static row meet. -/
structure Carrier {θ α η : Type*} (E : Finset η) (t : η → θ) (f : η → Fin 3 → α) where
  tau : ℂ
  coord : θ → ℂ
  slope : α → ℂ
  base : α → ℂ
  center : η → ℂ × ℂ
  fixed : ∀e∈E, (center e).2=tau*(center e).1+coord (t e)
  red : ∀e∈E,∀i, (center e).2=slope (f e i)*(center e).1+base (f e i)
  transverse : ∀e∈E,∀i, slope (f e i)≠tau
  distinct : ∀e∈E, Function.Injective (fun i => (slope (f e i),base (f e i)))

/-- The affine change `(x',y')=(y-τ*x,x)` puts the designated family vertical. -/
noncomputable def turn (τ m b : ℂ) : Line := ⟨(m-τ)⁻¹,-b/(m-τ)⟩

lemma turn_inj {τ m n b c : ℂ} (h : m≠τ) (heq : turn τ m b=turn τ n c) : (m,b)=(n,c) := by
  have h1 : (m-τ)⁻¹=(n-τ)⁻¹ := congrArg Line.slope heq
  have hmn : n=m := (sub_left_inj.mp (inv_inj.mp h1)).symm
  subst n
  have h2 : -b/(m-τ) = -c/(m-τ) := congrArg Line.base heq
  field_simp [sub_ne_zero.mpr h] at h2
  exact Prod.ext rfl (neg_inj.mp h2)

lemma turn_eval {τ m b t : ℂ} {z : ℂ × ℂ} (h : m≠τ) (h₁ : z.2=τ*z.1+t)
    (h₂ : z.2=m*z.1+b) : (turn τ m b).eval t=z.1 := by
  dsimp [turn,Line.eval]
  field_simp [sub_ne_zero.mpr h]
  linear_combination h₂ - h₁

/-- Windows on the ACTUAL label types; no inverse recoding of chosen copies and
no injectivity of the complex geometry among distinct moving labels is needed. -/
theorem carrier_windows : ∃ C D : ℕ, ∀ {θ α η : Type*} (P : Finset θ) (V : Finset α)
    (E : Finset η) (t : η → θ) (f : η → Fin 3 → α) (A : Carrier E t f) {m : ℕ},
    1 ≤ m → Set.InjOn A.coord (↑P) → (∀p∈P,m≤deg E t p) → Windows C D m P V E t f := by
  obtain ⟨C,D,hCD⟩ := labelled_windows
  refine ⟨C,D,?_⟩
  intro θ α η P V E t f A m hm hi hd
  let y (r) := turn A.tau (A.slope r) (A.base r)
  refine hCD P V E t f A.coord y hm hi hd ?_ ?_
  · intro e he i j h
    exact A.distinct e he (turn_inj (A.transverse e he i) h)
  · intro e he i j
    exact (turn_eval (A.transverse e he i) (A.fixed e he) (A.red e he i)).trans
      (turn_eval (A.transverse e he j) (A.fixed e he) (A.red e he j)).symm

/-- Exact (not limiting) parallel-family drawing on a dense finite subweb gives
arbitrarily many simultaneous copies on TRUE primary static and moving IDs.
The moving secondary lines need only be distinct within each marked event. -/
theorem carrier_bundle {d : ℕ} (hd : 0<d) : ∃ a l b : ℕ, ∀ k s : ℕ, 0<k → 0<s →
    ∃ N : ℕ, ∀ {θ α η : Type*} (P : Finset θ) (V : Finset α) (E : Finset η)
      (t : η → θ) (f : η → Fin 3 → α) {n : ℕ}, N≤n → P.card≤n → V.card≤n → n^2≤d*E.card →
      (∀ e∈E, t e∈P) → (∀ e∈E,∀i, f e i∈V) →
      (∀ i, Set.InjOn (fun e => (t e,f e i)) (↑E)) →
      (∀ i j : Fin 3,i≠j → Set.InjOn (fun e => (f e i,f e j)) (↑E)) →
      ∀ A : Carrier E t f, Set.InjOn A.coord (↑P) →
      ∃ (Z : Finset θ) (σ : Equiv.Perm (Fin 3)) (T : Finset (θ × (Fin 3 → Fin (l*k)))),
        Z ⊆ P ∧ Z.card=a*k ∧ (∀w∈T,w.1∈Z) ∧ k^2 ≤ b*T.card ∧
          Nonempty (Copies s T E t (fun e i => f e (σ i))) := by
  obtain ⟨C,D,hCD⟩ := carrier_windows
  obtain ⟨a,l,b,hh⟩ := windows_bundle (Nat.mul_pos (by decide : 0<2) hd) C D
  refine ⟨a,l,b,?_⟩
  intro k s hk hs
  obtain ⟨N,hN⟩ := hh k s hk hs
  refine ⟨N+1,?_⟩
  intro θ α η P V E t f n hn hP hV he ht hf htp hff A hi
  obtain ⟨P',hsub,m,h1,h2,hmin⟩ := rich_static P V E t (fun e => f e 0) ht (fun e he => hf e he 0)
    (htp 0) (by omega) hP hV he
  have hm : 1 ≤ m := by
    by_contra! hm
    have hzero : m=0 := by omega
    rw [hzero,mul_zero] at h2
    omega
  obtain ⟨Z,σ,T,hZ,hrest⟩ := hN P' V E t f (by omega) hV h1 h2
    (hCD P' V E t f A hm (Set.InjOn.mono hsub hi) hmin) hf htp hff
  exact ⟨Z,σ,T,hZ.trans hsub,hrest⟩

end Erdos101.Multicopy25

#print axioms Erdos101.Multicopy25.carrier_windows
#print axioms Erdos101.Multicopy25.carrier_bundle
