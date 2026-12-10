import Submission.Proof.SecantZoom
/-! # Hereditary counting currency for superposed cells
All three lists are lists of actual physical pins. Constants in `Law` and
`Relative` are outside the table quantifier. -/
namespace PlaceOrder
noncomputable section
open SecantZoom Finset
open scoped Classical
variable {I J : Type*}

abbrev mass (T : Table) : ℝ := T.sites.card
abbrev size (T : Table) : ℝ := T.pins.card
abbrev Law (P : Table → Prop) := ∀ ε : ℝ, 0<ε → ∃ K : ℝ, 0≤K ∧ ∀ T, P T → mass T ≤ ε*(size T)^2+K
abbrev Relative (P : Table → Prop) := ∀ ε : ℝ, 0<ε → ∃ K : ℝ, 0≤K ∧ ∀ T (S : Finset ℂ) (hs : S ⊆ T.sites),
  P (T.restrict S hs) → (S.card:ℝ) ≤ ε*(lists T S).W+K

theorem role_sub (T : Table) {S : Finset ℂ} (hs : S ⊆ T.sites) (i : Fin 3) : role T S i ⊆ T.pins := by
  rintro _ hp; obtain ⟨h,hh,rfl⟩ := mem_image.mp hp; exact T.pin_mem _ (hs hh) _

theorem pin_budget (T : Table) (S : Finset ℂ) (hs : S ⊆ T.sites) : (T.restrict S hs).pins.card ≤ 3*(lists T S).N := by
  let L := lists T S
  have sub : (T.restrict S hs).pins ⊆ L.a ∪ L.b ∪ L.c := by
    intro p hp; obtain ⟨h,hh,hp⟩ := mem_biUnion.mp hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ (role_mem _ hh 0))
    · exact mem_union_left _ (mem_union_right _ (role_mem _ hh 1))
    · exact mem_union_right _ (role_mem _ hh 2)
  have a : L.a.card ≤ L.N := (le_max_left ..).trans (le_max_left ..)
  have b : L.b.card ≤ L.N := (le_max_right ..).trans (le_max_left ..)
  have c : L.c.card ≤ L.N := le_max_right ..
  change _ ≤ 3*L.N; have := card_le_card sub; have := card_union_le L.a L.b; have := card_union_le (L.a∪L.b) L.c; omega

theorem Law.relative {P} (H : Law P) : Relative P := by
  intro ε he; obtain ⟨K,hK,H⟩ := H (ε^3/36) (by positivity); refine ⟨K,hK,fun T S hs h => ?_⟩
  by_cases neg : ε*(lists T S).W ≤ S.card
  · have b := balance T hs he neg; have p : size (T.restrict S hs) ≤ 3*((lists T S).N:ℝ) := by exact_mod_cast pin_budget T S hs
    have k := H _ h; change (S.card:ℝ) ≤ _ at k
    nlinarith only [k,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) p 2) (show 0≤ε^3/36 by positivity),mul_le_mul_of_nonneg_left b he.le]
  · linarith

theorem Law.threshold {P} (H : Law P) {ε : ℝ} (he : 0<ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ T, T.pins.card ≤ n → P T → mass T ≤ ε*(n:ℝ)^2 := by
  obtain ⟨K,hK,h⟩ := H (ε/2) (half_pos he); obtain ⟨N,hN⟩ := exists_nat_gt (2*K/ε+1)
  refine ⟨N,fun n hn T hp p => ?_⟩; have q := h T p; have lb := hN.trans_le (Nat.cast_le.mpr hn)
  have en : 2*K/ε < n := by linarith
  have nn : 1 ≤ (n:ℝ) := by linarith only [lb,show 0≤2*K/ε by positivity]
  nlinarith only [q,(div_lt_iff₀ he).mp en,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hp : size T ≤ n) 2) he.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nn (Nat.cast_nonneg n)) he.le]

def fiber (T : Table) (key : ℂ → I) (u : I) := T.sites.filter (fun h => key h=u)
theorem fiber_sub (T : Table) (z : ℂ → I) (u : I) : fiber T z u ⊆ T.sites := filter_subset ..
theorem fiber_eq {T : Table} {z : ℂ → I} {u h} (hh : h∈fiber T z u) : z h=u := (mem_filter.mp hh).2
theorem fiber_mem {T : Table} {z : ℂ → I} {u h} (hh : h∈T.sites) (he : z h=u) : h∈fiber T z u := mem_filter.mpr ⟨hh,he⟩
def cells (T : Table) (key : ℂ → I) := T.sites.image key

theorem representatives (S : Finset ℂ) (z : ℂ → I) : ∃ R ⊆ S, Set.InjOn z R ∧ R.card=(S.image z).card := by
  let U := S.image z
  let pick (u : I) := if h : u ∈ U then (mem_image.mp h).choose else 0
  have spec {u} (h : u ∈ U) : pick u ∈ S ∧ z (pick u)=u := by dsimp only [pick]; rw [dif_pos h]; exact (mem_image.mp h).choose_spec
  refine ⟨U.image pick,?_,?_,card_image_of_injOn (fun u hu v hv e => (spec hu).2.symm.trans ((congrArg z e).trans (spec hv).2))⟩
  · intro x hx; obtain ⟨u,hu,rfl⟩ := mem_image.mp hx; exact (spec hu).1
  · intro x hx y hy eq; obtain ⟨u,hu,rfl⟩ := mem_image.mp hx; obtain ⟨v,hv,rfl⟩ := mem_image.mp hy; exact congrArg pick ((spec hu).2.symm.trans (eq.trans (spec hv).2))

/-- `Exposure` counts *all pairs in the Cartesian child lists*, not just the
pairs co-nominated on one mark. -/
def Exposure (T : Table) (z : ℂ → I) (i j : Fin 3) (d : ℕ) := ∀ p q : ℂ,
  ((cells T z).filter (fun u => p ∈ role T (fiber T z u) i ∧ q ∈ role T (fiber T z u) j)).card ≤ d

theorem expose_by (T : Table) (z : ℂ → I) {i j : Fin 3} {d : ℕ}
    (h : ∀ p q, ∃ U : Finset I, U.card ≤ d ∧ ∀ f ∈ T.sites, ∀ g ∈ T.sites, T.w f i=p → T.w g j=q → z f=z g → z f ∈ U) : Exposure T z i j d := by
  intro p q; obtain ⟨U,hU,cap⟩ := h p q; apply (card_le_card ?_).trans hU; intro u hu
  obtain ⟨_,⟨f,hf,ef⟩,g,hg,eg⟩ : u ∈ cells T z ∧ (∃ f ∈ fiber T z u, T.w f i=p) ∧ ∃ g ∈ fiber T z u, T.w g j=q := by
    obtain ⟨a,b,c⟩ := mem_filter.mp hu; exact ⟨a,mem_image.mp b,mem_image.mp c⟩
  obtain ⟨hf',ef'⟩ := mem_filter.mp hf; obtain ⟨hg',eg'⟩ := mem_filter.mp hg
  exact ef' ▸ cap _ hf' _ hg' ef eg (ef'.trans eg'.symm)

theorem expose_sum {T : Table} {z : ℂ → I} {i j : Fin 3} {d : ℕ} (E : Exposure T z i j d) :
    (∑ u ∈ cells T z, (role T (fiber T z u) i).card*(role T (fiber T z u) j).card) ≤ d*((role T T.sites i).card*(role T T.sites j).card) := by
  let P := role T T.sites i ×ˢ role T T.sites j
  let r (u : I) (pq : ℂ × ℂ) := pq.1 ∈ role T (fiber T z u) i ∧ pq.2 ∈ role T (fiber T z u) j
  have eq (u) : P.bipartiteAbove r u = role T (fiber T z u) i ×ˢ role T (fiber T z u) j := by
    ext p; simp only [bipartiteAbove,P,mem_filter,mem_product,r]; exact and_iff_right_of_imp (fun h => ⟨image_subset_image (filter_subset ..) h.1,image_subset_image (filter_subset ..) h.2⟩)
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=cells T z) (t:=P) r
  simp only [eq,card_product] at h; rw [h]; simpa [P,r,bipartiteBelow,card_product,mul_comm] using sum_le_card_nsmul P _ d (fun p _ => E p.1 p.2)

/-- Unbalanced Hölder on the three pair arrays. The budgets can include
intersection multiplicities (two for two distinct reciprocal graphs). -/
theorem holder (U : Finset I) (L : I → Lists) {A B C : ℝ}
    (a : (∑ i ∈ U, ((L i).a.card:ℝ)*(L i).b.card) ≤ A)
    (b : (∑ i ∈ U, ((L i).a.card:ℝ)*(L i).c.card) ≤ B)
    (c : (∑ i ∈ U, ((L i).b.card:ℝ)*(L i).c.card) ≤ C) : (∑ i ∈ U, (L i).W) ≤ rt (A*B*C) := by
  let f i : ℝ := (L i).a.card*(L i).b.card; let g i : ℝ := (L i).a.card*(L i).c.card; let h i : ℝ := (L i).b.card*(L i).c.card
  have cube (i) : (L i).W^3=f i*g i*h i := by rw [Lists.cube]; simp only [Lists.prod,Nat.cast_mul,f,g,h]; ring
  have af : ∀ i, 0≤f i := fun i => by dsimp [f]; positivity
  have bg : ∀ i, 0≤g i := fun i => by dsimp [g]; positivity
  have ch : ∀ i, 0≤h i := fun i => by dsimp [h]; positivity
  have A0 := (sum_nonneg (fun i (_:i∈U) => af i)).trans a; have B0 := (sum_nonneg (fun i (_:i∈U) => bg i)).trans b; have C0 := (sum_nonneg (fun i (_:i∈U) => ch i)).trans c
  by_cases big : 0<A ∧ 0<B ∧ 0<C
  · obtain ⟨pa,pb,pc⟩ := big; let R := rt (A*B*C); have pr : 0<R := rt_pos (by positivity)
    have pointwise i : 3*((L i).W/R) ≤ f i/A+g i/B+h i/C := by
      have eq : ((L i).W/R)^3 = (f i/A)*(g i/B)*(h i/C) := by rw [div_pow,cube,rt_cube (by positivity)]; ring
      linarith only [hellinger (div_nonneg (af _) pa.le) (div_nonneg (bg _) pb.le) (div_nonneg (ch _) pc.le) eq,sq_nonneg (Real.sqrt (f i/A)-Real.sqrt (g i/B))]
    have sm := sum_le_sum (s:=U) (fun i _ => pointwise i); simp only [← mul_sum,sum_add_distrib,← sum_div] at sm
    apply (div_le_one pr).mp; linarith only [sm,(div_le_one pa).mpr a,(div_le_one pb).mpr b,(div_le_one pc).mpr c]
  · have zz : A=0 ∨ B=0 ∨ C=0 := by grind
    have each {l : I → ℝ} (nn : ∀ i, 0≤l i) (le : ∑ i ∈ U, l i ≤ 0) {i} (hi : i∈U) := le_antisymm ((single_le_sum (fun j _ => nn j) hi).trans le) (nn i)
    have van (i) (hi : i∈U) : (L i).W=0 := by
      have e := cube i; rcases zz with eq|eq|eq <;> subst_vars
      · rw [each af a hi,zero_mul,zero_mul] at e; simpa using e
      · rw [each bg b hi,mul_zero,zero_mul] at e; simpa using e
      · rw [each ch c hi,mul_zero] at e; simpa using e
    rw [sum_eq_zero van]; exact rt_nn (by positivity)

theorem Exposure.mono {T : Table} {z : ℂ → I} {i j : Fin 3} {a b : ℕ} (h : Exposure T z i j a) (le : a≤b) : Exposure T z i j b := fun p q => (h p q).trans le

/-- The sharp parent-list version of the cell budget. In particular the
price of two reciprocal branches in AB, with one in AC and BC, is just ∛2. -/
theorem exposure_holder (T : Table) (z : ℂ → I) {a b c : ℕ} (ab : Exposure T z 0 1 a) (ac : Exposure T z 0 2 b) (bc : Exposure T z 1 2 c) :
    ∑ u ∈ cells T z, (lists T (fiber T z u)).W ≤ rt ((a:ℝ)*b*c)*(lists T T.sites).W := by
  have arr {i j : Fin 3} {d : ℕ} (e : Exposure T z i j d) : ∑ u ∈ cells T z, ((role T (fiber T z u) i).card:ℝ)*(role T (fiber T z u) j).card ≤ d*(((role T T.sites i).card:ℝ)*(role T T.sites j).card) := by exact_mod_cast expose_sum e
  apply (holder (cells T z) (fun u => lists T (fiber T z u)) (arr ab) (arr ac) (arr bc)).trans
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (mul_nonneg (rt_nn (by positivity)) (lists T T.sites).W_nonneg)
  rw [rt_cube (by positivity),mul_pow,rt_cube (by positivity),Lists.cube]; simp only [Lists.prod,lists,Nat.cast_mul]; ring_nf; rfl

/-- Budget version, with one harmless common multiplicity. -/
theorem cell_budget (T : Table) (z : ℂ → I) {d : ℕ} (ab : Exposure T z 0 1 d) (ac : Exposure T z 0 2 d) (bc : Exposure T z 1 2 d) :
    ∑ u ∈ cells T z, (lists T (fiber T z u)).W ≤ d*(size T)^2 := by
  have bound {i j : Fin 3} (e : Exposure T z i j d) : ∑ u ∈ cells T z, ((role T (fiber T z u) i).card:ℝ)*(role T (fiber T z u) j).card ≤ d*(size T)^2 := by
    exact_mod_cast (expose_sum e).trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul (card_le_card (role_sub T Subset.rfl i)) (card_le_card (role_sub T Subset.rfl j))).trans_eq (pow_two _).symm))
  have le := holder (cells T z) (fun u => lists T (fiber T z u)) (bound ab) (bound ac) (bound bc)
  apply le.trans; apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity); rw [rt_cube (by positivity)]; ring_nf; rfl

theorem cell_count (T : Table) (z : ℂ → I) {e K : ℝ} (he : 0≤e) {d : ℕ}
    (ab : Exposure T z 0 1 d) (ac : Exposure T z 0 2 d) (bc : Exposure T z 1 2 d)
    (bill : ∀ u ∈ cells T z, ((fiber T z u).card:ℝ) ≤ e*(lists T (fiber T z u)).W+K) :
    mass T ≤ e*d*(size T)^2+K*(cells T z).card := by
  have eq : T.sites.card=∑ u ∈ cells T z, (fiber T z u).card := card_eq_sum_card_fiberwise (fun h hh => mem_image_of_mem z hh)
  have h := sum_le_sum bill; rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  change (T.sites.card:ℝ) ≤ _; rw [eq,Nat.cast_sum]; linarith only [h,mul_le_mul_of_nonneg_left (cell_budget T z ab ac bc) he]

/-- The additive constants charge ONE representative per occupied cell. This
is also the small-cell bound: cells with W≤t cost at most 2t per representative. -/
theorem split_law {P Q : Table → Prop} (rel : Relative Q) (d : ℕ) (occ : ∀ η : ℝ, 0<η → ∃ K : ℝ, 0≤K ∧ ∀ T, P T →
    ∃ (I : Type*) (z : ℂ → I), Exposure T z 0 1 d ∧ Exposure T z 0 2 d ∧ Exposure T z 1 2 d ∧
    (∀ u ∈ cells T z, Q (T.restrict (fiber T z u) (filter_subset ..))) ∧ ((cells T z).card:ℝ) ≤ η*(size T)^2+K) : Law P := by
  intro ε he; let e := ε/(2*(d+1:ℝ)); have ep : 0<e := by dsimp [e]; positivity
  obtain ⟨K,hK,child⟩ := rel e ep; let η := ε/(2*(K+1)); have hp : 0<η := by dsimp [η]; positivity
  obtain ⟨L,hL,sub⟩ := occ η hp; refine ⟨K*L,by positivity,fun T p => ?_⟩
  obtain ⟨I,z,ab,ac,bc,cert,cost⟩ := sub T p
  have b := cell_count T z ep.le ab ac bc (fun u hu => child T _ _ (cert u hu))
  have h1 : e*(2*(d+1:ℝ))=ε := div_mul_cancel₀ _ (by positivity)
  have h2 : η*(2*(K+1))=ε := div_mul_cancel₀ _ (by positivity)
  nlinarith only [b,mul_le_mul_of_nonneg_left cost hK,mul_le_mul_of_nonneg_right (show e*d+K*η≤ε by linarith) (sq_nonneg (size T))]
end
end PlaceOrder
