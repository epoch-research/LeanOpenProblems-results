import Submission.KineticBand

/-! # Ordered physical arcs with a finite equality-locus bound

Enclosing intervals of consecutive reversals contain an actual coincidence by the IVT.
For either parity of the left endpoint their closed intervals are disjoint. The injection
into physical coincidence points with one parity bit operates across the entire arc family.
-/

open Finset
open scoped BigOperators

namespace Erdos1083.CurvePalette

variable {A X I : Type*}

/-- Disjoint physical graphs, each observed at finitely many parameter values. The data
`joint` says that the disjoint union of parametrizations is one-to-one on their domains. -/
structure Arcs (A X : Type*) where
  strips : Finset A
  domain : A → Set ℝ
  site : A → Finset ℝ
  point : A → ℝ → X
  ord : ∀ a ∈ strips, (domain a).OrdConnected
  inside : ∀ a ∈ strips, ↑(site a) ⊆ domain a
  joint : ∀ a ∈ strips, ∀ b ∈ strips, ∀ u ∈ domain a, ∀ v ∈ domain b,
    point a u = point b v → a=b ∧ u=v

namespace Arcs

variable (D : Arcs A X)

/-- The physical union of the parameterized curves, not just the sampled sites. -/
def carrier : Set X := { x | ∃ a ∈ D.strips, ∃ t ∈ D.domain a, D.point a t = x }

noncomputable def time (a : A) (i : ℕ) : ℝ := if h : i < (D.site a).card then
  (D.site a).orderEmbOfFin rfl ⟨i,h⟩ else 0

lemma time_mem {a : A} {i : ℕ} (h : i < (D.site a).card) : D.time a i ∈ D.site a := by
  simp [time,dif_pos h]

lemma time_strict {a : A} {i j : ℕ} (hij : i<j) (hj : j < (D.site a).card) : D.time a i < D.time a j := by
  simpa [time,hij.trans hj,hj] using (D.site a).orderEmbOfFin rfl |>.strictMono
    (show (⟨i,hij.trans hj⟩ : Fin (D.site a).card) < ⟨j,hj⟩ from hij)

/-- For a physical real-valued family, any order change on a sample interval yields
a meeting point, including endpoint zeros due to tie breaks. -/
lemma meet_of_flip [LinearOrder I] (a : A) (ha : a ∈ D.strips) (w : X → I → ℝ)
    (i j : I) (hc₁ : ContinuousOn (fun u => w (D.point a u) i) (D.domain a))
    (hc₂ : ContinuousOn (fun u => w (D.point a u) j) (D.domain a))
    {t : ℕ} (ht : t+1 < (D.site a).card)
    (he : ¬(Kinetic.before (w (D.point a (D.time a t))) j i ↔
             Kinetic.before (w (D.point a (D.time a (t+1)))) j i)) :
    ∃u∈Set.Icc (D.time a t) (D.time a (t+1)), w (D.point a u) i = w (D.point a u) j := by
  let f := fun u => w (D.point a u) i - w (D.point a u) j
  have huv := (D.time_strict (Nat.lt_succ_self t) ht).le
  have hC := (hc₁.sub hc₂).mono ((D.ord a ha).out (D.inside a ha (D.time_mem (by omega : t < _)))
    (D.inside a ha (D.time_mem ht)))
  have hzero : 0 ∈ f '' Set.Icc (D.time a t) (D.time a (t+1)) := by
    change ContinuousOn f _ at hC
    by_contra hn
    have hleft : ¬(0 ∈ Set.Icc (f (D.time a t)) (f (D.time a (t+1)))) := fun h => hn (intermediate_value_Icc huv hC h)
    have hright : ¬(0 ∈ Set.Icc (f (D.time a (t+1))) (f (D.time a t))) := fun h => hn (intermediate_value_Icc' huv hC h)
    simp only [Set.mem_Icc, f, sub_nonpos, sub_nonneg] at hleft hright
    exact he (by unfold Kinetic.before; grind)
  obtain ⟨u,hu,eqn⟩ := hzero
  exact ⟨u,hu,sub_eq_zero.mp eqn⟩

/-- If the full meeting set has at most `e` physical points (as tested by arbitrary finite
subsets), a pair of graphs changes order at most `2*e` times across the disjoint arcs. -/
theorem sum_flips_le [LinearOrder I] (w : X → I → ℝ) (i j : I) (e : ℕ)
    (hc : ∀ a ∈ D.strips, ∀ k, k=i ∨ k=j → ContinuousOn (fun u => w (D.point a u) k) (D.domain a))
    (hb : ∀ W : Finset X, (∀ x∈W, x∈D.carrier ∧ w x i = w x j) → W.card ≤ e) :
    ∑ a ∈ D.strips, Kinetic.flips (fun t => w (D.point a (D.time a t))) (D.site a).card j i ≤ 2*e := by
  classical
  let B a := (range ((D.site a).card-1)).filter fun t => ¬ (
    Kinetic.before (w (D.point a (D.time a t))) j i ↔ Kinetic.before (w (D.point a (D.time a (t+1)))) j i)
  let H : Finset ((a : A) × ℕ) := D.strips.sigma B
  have aux (s : (a : A) × ℕ) (hs : s∈H) : ∃u∈Set.Icc (D.time s.1 s.2) (D.time s.1 (s.2+1)), w (D.point s.1 u) i = w (D.point s.1 u) j := by
    obtain ⟨ha,hf⟩ := mem_sigma.mp hs
    obtain ⟨ht,he⟩ := mem_filter.mp hf
    exact D.meet_of_flip _ ha w i j (hc _ ha _ (Or.inl rfl)) (hc _ ha _ (Or.inr rfl)) (by have := mem_range.mp ht; omega) he
  let u (s : (a : A) × ℕ) : ℝ := if hs : s ∈ H then (aux s hs).choose else 0
  have hs {s : (a : A) × ℕ} (h : s∈H) : u s∈Set.Icc (D.time s.1 s.2) (D.time s.1 (s.2+1)) ∧ w (D.point s.1 (u s)) i = w (D.point s.1 (u s)) j := by
    simpa [u,h] using (aux s h).choose_spec
  have hlt {s : (a : A) × ℕ} (h : s∈H) : s.2+1 < (D.site s.1).card := by
    have := mem_range.mp (mem_filter.mp (mem_sigma.mp h).2).1; omega
  have hdom {s : (a : A) × ℕ} (h : s∈H) : u s ∈ D.domain s.1 := by
    have ha := (mem_sigma.mp h).1
    exact (D.ord _ ha).out (D.inside _ ha (D.time_mem (by have := hlt h; omega))) (D.inside _ ha (D.time_mem (hlt h))) (hs h).1
  let phys (s : (a : A) × ℕ) := D.point s.1 (u s)
  let W := H.image phys
  have hW : W.card ≤ e := hb W (by
    intro x hx; obtain ⟨s,hh,rfl⟩ := mem_image.mp hx; exact ⟨⟨_,(mem_sigma.mp hh).1,_,hdom hh,rfl⟩,(hs hh).2⟩)
  have hinj : H.card ≤ (W ×ˢ range 2).card := by
    apply card_le_card_of_injOn (fun s => (phys s,s.2%2))
    · intro s hh; exact mem_product.mpr ⟨mem_image_of_mem _ hh,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    · rintro ⟨a,t⟩ hp ⟨b,v⟩ hq he
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      obtain ⟨rfl,hu⟩ := D.joint a (mem_sigma.mp hp).1 b (mem_sigma.mp hq).1 _ (hdom hp) _ (hdom hq) he₁
      have hstep : ∀ s₁ s₂ : ℕ, ∀ h₁ : (⟨a,s₁⟩ : (a : A) × ℕ) ∈ H, ∀ h₂ : (⟨a,s₂⟩ : (a : A) × ℕ) ∈ H,
          u ⟨a,s₁⟩ = u ⟨a,s₂⟩ → s₁ ≤ s₂+1 := by
        intro s₁ s₂ h₁ h₂ hu'; by_contra! hn
        have htop := D.time_strict hn (lt_trans (Nat.lt_succ_self _) (hlt h₁))
        have hlow := (hs h₁).1.1; have hup := (hs h₂).1.2
        rw [hu'] at hlow
        exact htop.not_ge (hlow.trans hup)
      have hpq := hstep _ _ hp hq hu; have hqp := hstep _ _ hq hp hu.symm
      change t%2 = v%2 at he₂
      have : t=v := by omega
      subst v; rfl
  rw [card_product,card_range] at hinj
  have hcard : H.card = ∑ a ∈ D.strips, Kinetic.flips (fun t => w (D.point a (D.time a t))) (D.site a).card j i := card_sigma _ _
  omega

lemma time_inj {a : A} {i j : ℕ} (hi : i < (D.site a).card) (hj : j < (D.site a).card) (he : D.time a i = D.time a j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((D.time_strict h hj).ne he).elim
  · exact h
  · exact ((D.time_strict h hi).ne he.symm).elim

/-- The physical sites are distinct, so the total number of observations is at most
the size of any ambient finite point set containing them. -/
lemma mass_le (P : Finset X) (hP : ∀ a ∈ D.strips, ∀ t∈D.site a, D.point a t ∈ P) :
    ∑ a ∈ D.strips, (D.site a).card ≤ P.card := by
  classical
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun s => D.point s.1 s.2)
  · intro s h; exact hP _ (mem_sigma.mp h).1 _ (mem_sigma.mp h).2
  · rintro ⟨a,t⟩ ha ⟨b,u⟩ hb htu
    obtain ⟨ha,h₁⟩ := mem_sigma.mp ha; obtain ⟨hb,h₂⟩ := mem_sigma.mp hb
    obtain ⟨rfl,rfl⟩ := D.joint a ha b hb _ (D.inside _ ha h₁) _ (D.inside _ hb h₂) htu
    rfl

end Arcs
open EuclideanGeometry
open scoped Pointwise
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Three distinct points on any one sphere are not collinear. -/
lemma not_collinear_sphere {p q r c : X} (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (heq : dist q c = dist p c) (her : dist r c = dist p c) : ¬ Collinear ℝ ({p,q,r} : Set X) := by
  intro h
  have h' : Collinear ℝ ({p,r,q} : Set X) := by simpa only [Set.pair_comm r q] using h
  have h₁ := (h.wbtw_of_dist_eq_of_dist_le rfl heq.le her hpr).dist_add_dist
  have h₂ := (h'.wbtw_of_dist_eq_of_dist_le rfl her.le heq hpq).dist_add_dist
  rw [dist_comm r q] at h₂
  linarith [dist_pos.mpr hqr]

/-- At most two points have prescribed distances from three noncollinear anchors. -/
lemma three_anchors [FiniteDimensional ℝ X] (hd : Module.finrank ℝ X ≤ 3) (anchors : Set X) (B : Finset X)
    (hn : ¬ Collinear ℝ anchors) (hc : ∀ p∈B, ∀ q∈B, ∀ x∈anchors, dist p x = dist q x) :
    B.card ≤ 2 := by
  classical
  have hBA : vectorSpan ℝ (B:Set X) ≤ (vectorSpan ℝ anchors)ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p,hp,q,hq,rfl⟩
    change p -ᵥ q ∈ (vectorSpan ℝ anchors)ᗮ
    rw [Submodule.mem_orthogonal]; intro u hu
    induction hu using Submodule.span_induction with
    | mem v hv => obtain ⟨x,hx,y,hy,rfl⟩ := hv
                  exact inner_vsub_vsub_of_dist_eq_of_dist_eq (hc q hq p hp y hy) (hc q hq p hp x hx)
    | zero => simp
    | add u v hu hv ih₁ ih₂ => rw [inner_add_left,ih₁,ih₂,add_zero]
    | smul a u hu ih => rw [inner_smul_left,ih,mul_zero]
  have hnon : anchors.Nonempty := by
    by_contra he; apply hn
    rw [Set.not_nonempty_iff_eq_empty.mp he]; exact collinear_empty _ _
  rw [collinear_iff_finrank_le_one] at hn
  have hdA := (vectorSpan ℝ anchors).finrank_add_finrank_orthogonal
  have hdB := Submodule.finrank_mono hBA
  have hcol : Collinear ℝ (B:Set X) := collinear_iff_finrank_le_one.mpr (by omega)
  by_contra! h
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := two_lt_card.mp h
  obtain ⟨c,hcanc⟩ := hnon
  apply not_collinear_sphere (c:=c) hpq hpr hqr (hc q hq p hp c hcanc) (hc r hr p hp c hcanc)
  exact hcol.subset (Set.insert_subset_iff.mpr ⟨hp,Set.insert_subset_iff.mpr ⟨hq,Set.singleton_subset_iff.mpr hr⟩⟩)


namespace Arcs

variable (D : Arcs A X) [FiniteDimensional ℝ X]

lemma queries_le_two (hd : Module.finrank ℝ X ≤ 3) (P : Finset X) (a:A) (S:Finset ℝ)
    (hn : ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a, t≠u → t≠v → u≠v →
      ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}: Set X))
    (U : Finset (ℕ×ℝ)) (hU : U ∈ ((range (D.site a).card) ×ˢ S).powersetCard 3) :
    (P.filter fun p => ∀ y∈U, dist p (D.point a (D.time a y.1)) = y.2).card ≤ 2 := by
  classical
  let B := P.filter fun p => ∀ y∈U, dist p (D.point a (D.time a y.1)) = y.2
  change B.card ≤ 2
  by_cases hem : B.Nonempty
  · obtain ⟨p,hp⟩ := hem
    have ht {x : ℕ×ℝ} (hx:x∈U) : x.1 < (D.site a).card := mem_range.mp (mem_product.mp ((mem_powersetCard.mp hU).1 hx)).1
    have inj {x y : ℕ×ℝ} (hx:x∈U) (hy:y∈U) (hxy:x≠y) : D.time a x.1 ≠ D.time a y.1 := by
      intro h
      apply hxy
      have h' := D.time_inj (ht hx) (ht hy) h
      have h₁ := (mem_filter.mp hp).2 x hx; have h₂ := (mem_filter.mp hp).2 y hy
      exact Prod.ext h' (by rw [← h₁, ← h₂, h'])
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp (show 2<U.card by rw [(mem_powersetCard.mp hU).2]; decide)
    let V : Set X := {D.point a (D.time a x.1),D.point a (D.time a y.1),D.point a (D.time a z.1)}
    apply three_anchors hd V _ (hn _ (D.time_mem (ht hx)) _ (D.time_mem (ht hy)) _ (D.time_mem (ht hz)) (inj hx hy hxy) (inj hx hz hxz) (inj hy hz hyz))
    intro i hi j hj w hw
    have HB (v : ℕ×ℝ) (hv:v∈U) : dist i (D.point a (D.time a v.1)) = dist j (D.point a (D.time a v.1)) :=
      ((mem_filter.mp hi).2 v hv).trans ((mem_filter.mp hj).2 v hv).symm
    rcases hw with h|h|h
    · rw [h]; exact HB _ hx
    · rw [h]; exact HB _ hy
    · change w=D.point a (D.time a z.1) at h; rw [h]; exact HB _ hz
  · simp [not_nonempty_iff_eq_empty.mp hem]

/-- The direct arc estimate with a common parameter `h`. Identically tied graphs need
no special treatment, since every relative order is fixed. Meeting bounds on all other
pairs are checked on physical points anywhere on the curves (not just in `P`). -/
theorem dist_arcs_scaled (hd : Module.finrank ℝ X ≤ 3) (P : Finset X) {h K e : ℕ}
    (hh : 12 ≤ h) (hk : P.card ≤ K*h^6) (hp : 48*(distinctDistances P+1)*h^2 ≤ P.card) (h3 : h^3 ≤ P.card)
    (hc : ∀ a ∈ D.strips, ContinuousOn (D.point a) (D.domain a))
    (hs : ∀ a ∈ D.strips, ∀ t ∈ D.site a, D.point a t ∈ P)
    (hn : ∀ a ∈ D.strips, ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a, t≠u → t≠v → u≠v →
      ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}: Set X))
    (hb : ∀ i ∈ P, ∀ j ∈ P,
      (∀ x ∈ D.carrier, dist i x = dist j x) ∨
      (∀ W : Finset X, (∀ x∈W, x∈D.carrier ∧ dist i x = dist j x) → W.card ≤ e)) :
    ∑ a ∈ D.strips, (D.site a).card ≤ 64*D.strips.card+192*K*(2*e)*h^3 := by
  classical
  let : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let w (x i:X) := dist i x
  let S := insert 0 (distanceSet P)
  refine Kinetic.palette_arc_count D.strips (fun a => (D.site a).card) P S (fun a t => w (D.point a (D.time a t))) hh hk ?_ h3 ?_ ?_ ?_
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 48 (card_insert_le _ _))) hp
  · intro a ha t ht i hi
    have hx := hs a ha _ (D.time_mem ht)
    by_cases he : i = D.point a (D.time a t)
    · simp [w,S,he]
    · apply mem_insert_of_mem
      exact mem_image.mpr ⟨(i,D.point a (D.time a t)),mem_offDiag.mpr ⟨hi,hx,he⟩,rfl⟩
  · intro a ha; exact D.queries_le_two hd P a S (hn a ha)
  · intro i hi j hj
    rcases hb i hi j hj with h|h
    · have H a (ha : a∈D.strips) t (ht : t < (D.site a).card) : w (D.point a (D.time a t)) i = w (D.point a (D.time a t)) j :=
        h _ ⟨a,ha,_,D.inside a ha (D.time_mem ht),rfl⟩
      refine le_trans (show ∑ a ∈ D.strips, Kinetic.flips _ _ j i = 0 from ?_).le (Nat.zero_le _)
      apply sum_eq_zero; intro a ha
      apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
      intro t ht he
      have h₁ := mem_range.mp ht
      exact he (by simp [Kinetic.before,H a ha t (by omega),H a ha (t+1) (by omega)])
    · exact D.sum_flips_le w i j e (fun a ha k _ => by dsimp only [w]; fun_prop (disch := exact hc a ha)) h

private lemma scale_choice {s n:ℕ} (hlarge : 128^3*12^6 ≤ n) (hs : s^3 ≤ 8*n^2) :
    ∃ h:ℕ, 12≤h ∧ n≤(64*128^3)*h^6 ∧ 48*s*h^2 ≤ n ∧ h^3 ≤ n ∧ h^3 ≤ Nat.sqrt n := by
  let h := Nat.findGreatest (fun t:ℕ => 128^3*t^6 ≤ n) (n+1)
  have ht : 12 ≤ n+1 := by norm_num at hlarge; omega
  have H : 12 ≤ h := Nat.le_findGreatest ht hlarge
  have Hh : 128^3*h^6 ≤ n := Nat.findGreatest_spec (P := fun t:ℕ => 128^3*t^6 ≤ n) ht hlarge
  have hn : h^6 ≤ n := by norm_num at Hh; omega
  have hle : h ≤ n := le_trans (show h≤h^6 by simpa only [pow_one] using pow_le_pow_right' (by omega : 1≤h) (by decide : 1≤6)) hn
  have Hlt : n < 128^3*(h+1)^6 := lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun t:ℕ => 128^3*t^6 ≤ n) (Nat.lt_succ_self h) (Nat.succ_le_succ hle))
  have HK : n≤(64*128^3)*h^6 := calc
    n ≤ 128^3*(h+1)^6 := Hlt.le
    _ ≤ 128^3*(2*h)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring
  have Hb : (48*s*h^2)^3 ≤ n^3 := calc
    _ ≤ s^3*(128^3 * h^6)/8 := by 
      rw [Nat.le_div_iff_mul_le (by decide)]
      calc _ = (48^3*8)*(s^3*h^6) := by ring
           _ ≤ 128^3*(s^3*h^6) := Nat.mul_le_mul_right _ (by decide)
           _ = _ := by ring
    _ ≤ (8*n^2)*n/8 := by gcongr
    _ = _ := by rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]; ring
  exact ⟨h,H,HK,(Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp Hb, (pow_le_pow_right' (by omega : 1≤h) (by decide : 3≤6)).trans hn,
    Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact hn)⟩

/-- Deterministic square-root occupancy in dimension at most three, with constants independent
of the degree `e` and the size of the finite cloud. The count of observations is bounded by
a term linear in the number of arcs and a term linear in the number of intersections of any
non-identical pair of distance profiles. -/
theorem dist_arcs (hd : Module.finrank ℝ X ≤ 3) (P : Finset X) {e : ℕ}
    (hs₀ : (distinctDistances P)^3 ≤ P.card^2)
    (hc : ∀ a ∈ D.strips, ContinuousOn (D.point a) (D.domain a))
    (hs : ∀ a ∈ D.strips, ∀ t ∈ D.site a, D.point a t ∈ P)
    (hn : ∀ a ∈ D.strips, ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a, t≠u → t≠v → u≠v →
      ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}: Set X))
    (hb : ∀ i ∈ P, ∀ j ∈ P,
      (∀ x ∈ D.carrier, dist i x = dist j x) ∨
      (∀ W : Finset X, (∀ x∈W, x∈D.carrier ∧ dist i x = dist j x) → W.card ≤ e)) :
    ∑ a ∈ D.strips, (D.site a).card ≤ 64*D.strips.card+10^13*(1+e*Nat.sqrt P.card) := by
  by_cases hl : 128^3*12^6 ≤ P.card
  · have Hs : (distinctDistances P+1)^3 ≤ 8*P.card^2 := by
      by_cases h0 : distinctDistances P = 0
      · simp only [h0,zero_add,one_pow]; norm_num at hl; nlinarith
      · calc
          _ ≤ (2*distinctDistances P)^3 := Nat.pow_le_pow_left (by omega) _
          _ = 8*(distinctDistances P)^3 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hs₀
    obtain ⟨h,hh,HK,Hs',h3,h3'⟩ := scale_choice hl Hs
    apply (D.dist_arcs_scaled hd P hh HK Hs' h3 hc hs hn hb).trans
    grw [h3']; ring_nf; omega
  · have hc := D.mass_le P hs; norm_num at hl ⊢; omega

end Arcs
end Erdos1083.CurvePalette
