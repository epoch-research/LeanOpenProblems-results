import Submission.Scratch.FrozenRoster20
/-!
# The source aperture for an ordinary, named all-pair count
-/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Erdos101.PairAperture
open SitePalm PairCross FrozenPair
structure Names (A U : Type*) where
  active : Set ℕ
  label : ℕ → A
  intercept : ℕ → ℝ
  mark : ℕ → U
variable {A B U V : Type*}
def Names.roster (s : Names A U) (ids : Finset ℕ) : Roster ℕ A U :=
  ⟨ids,s.label,s.intercept,s.mark⟩
def moved (m b : ℝ) (y : Plane) : ℝ := b + m * y.1 - y.2
structure Move (m : A → ℝ) (y : Plane) (s s' : Names A U) (e : Equiv.Perm ℕ) : Prop where
  active : ∀ i, e i ∈ s'.active ↔ i ∈ s.active
  label : ∀ i ∈ s.active, s'.label (e i) = s.label i
  intercept : ∀ i ∈ s.active, s'.intercept (e i) = moved (m (s.label i)) (s.intercept i) y
  mark : ∀ i ∈ s.active, s'.mark (e i) = s.mark i
theorem Move.coeff {m : A → ℝ} {y : Plane} {s s' : Names A U} {e : Equiv.Perm ℕ}
    (h : Move m y s s' e) {i : ℕ} (hi : i ∈ s.active) :
    (m (s'.label (e i)),s'.intercept (e i)) =
      (m (s.label i),s.intercept i + m (s.label i)*y.1 - y.2) := by
  rw [h.label i hi,h.intercept i hi]; rfl
theorem cross_moved {m k : ℝ} (h : m ≠ k) (b c : ℝ) (y : Plane) :
    cross m k (moved m b y) (moved k c y) = cross m k b c - y := by
  have ho (l : ℝ) (p : Plane) : offset l (p-y) = moved l (offset l p) y := by
    dsimp [offset,moved]; ring
  rw [← cross_offset h (cross m k b c - y), ho, ho, offset_cross_left, offset_cross_right h]
abbrev NamePair := ℕ × ℕ
abbrev Tag (A B U V : Type*) := (A × B) × (U × V)
def pos (s : Names A U) (t : Names B V) (m : A → ℝ) (k : B → ℝ) (p : NamePair) : Plane :=
  cross (m (s.label p.1)) (k (t.label p.2)) (s.intercept p.1) (t.intercept p.2)
def tag (s : Names A U) (t : Names B V) (p : NamePair) : Tag A B U V :=
  ((s.label p.1,t.label p.2),s.mark p.1,t.mark p.2)
abbrev cloud (s : Names A U) (t : Names B V) (a b : Finset ℕ) (m : A → ℝ) (k : B → ℝ) :=
  (s.roster a).cloud (t.roster b) m k
def hits (s : Names A U) (t : Names B V) (m : A → ℝ) (k : B → ℝ) (y : Plane) : Set NamePair :=
  {p | p.1 ∈ s.active ∧ p.2 ∈ t.active ∧ pos s t m k p - y ∈ unitWindow}
def localRead {W : Type*} [AddCommMonoid W] [TopologicalSpace W] (s : Names A U) (t : Names B V)
    (m : A → ℝ) (k : B → ℝ) (f : Tag A B U V → W) : W :=
  ∑' p, (hits s t m k 0).indicator (fun q ↦ f (tag s t q)) p
def Slab (s : Names A U) (R : ℝ) (a : Finset ℕ) : Prop :=
  ∀ i, i ∈ a ↔ i ∈ s.active ∧ |s.intercept i| ≤ R
def radius (M : ℝ) (x : Plane) : ℝ := |x.2| + M * |x.1|
def Safe (M R : ℝ) (x : Plane) : Prop := 1 + M ≤ R * (1 - radius M x)
theorem safe_eventually {ι : Type*} {l : Filter ι} {R : ι → ℝ} (hR : Tendsto R l atTop)
    {M : ℝ} {x : Plane} (hx : x ∈ diamond M) : ∀ᶠ n in l, Safe M (R n) x := by
  have hd : 0 < 1-radius M x := sub_pos.mpr hx
  filter_upwards [hR.eventually_ge_atTop ((1+M)/(1-radius M x))] with n hn
  exact (div_le_iff₀ hd).mp hn
theorem safe_on_compact {ι : Type*} {l : Filter ι} {R : ι → ℝ} (hR : Tendsto R l atTop)
    {M : ℝ} {K : Set Plane} (hc : IsCompact K) (hi : K ⊆ diamond M) :
    ∀ᶠ n in l, ∀ x ∈ K, Safe M (R n) x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hne (f := radius M) (by unfold radius; fun_prop)
  filter_upwards [safe_eventually hR (hi hz),hR.eventually_ge_atTop 0] with n hn hpos x hx
  exact hn.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (hm hx) _) hpos)
theorem abs_offset_le {m M : ℝ} (hm : |m| ≤ M) (x : Plane) : |offset m x| ≤ radius M x := by
  calc |offset m x| ≤ |x.2| + |m*x.1| := abs_sub _ _
       _ ≤ radius M x := by rw [abs_mul]; unfold radius; gcongr
theorem source_offset {m M R : ℝ} (hm : |m| ≤ M) (hR : 0 ≤ R) {x p : Plane}
    (hx : Safe M R x) (hp : p - R • x ∈ unitWindow) : |offset m p| ≤ R := by
  let u := p - R • x
  obtain ⟨⟨ux0,ux1⟩,⟨uy0,uy1⟩⟩ : u ∈ unitWindow := hp
  have hu : |offset m u| ≤ 1+M := (abs_offset_le hm u).trans (by
    dsimp [radius]; rw [abs_of_nonneg ux0,abs_of_nonneg uy0]; nlinarith [mul_nonneg
      ((abs_nonneg m).trans hm) (sub_nonneg.mpr ux1)])
  have he : offset m p = R * offset m x + offset m u := by dsimp [u,offset]; ring
  rw [he]; calc _ ≤ |R * offset m x| + |offset m u| := abs_add_le _ _
                _ ≤ R * radius M x + (1+M) := by rw [abs_mul,abs_of_nonneg hR]; gcongr; exact abs_offset_le hm x
                _ ≤ R := by unfold Safe at hx; linarith
section Reindex
variable {s s' : Names A U} {t t' : Names B V} {m : A → ℝ} {k : B → ℝ}
  {y : Plane} {e d : Equiv.Perm ℕ}
theorem pos_reindex (hs : Move m y s s' e) (ht : Move k y t t' d) (sep : ∀ a b, m a ≠ k b)
    {p : NamePair} (hp : p.1 ∈ s.active) (hq : p.2 ∈ t.active) :
    pos s' t' m k ((e.prodCongr d) p) = pos s t m k p - y := by
  simpa only [pos, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hs.label _ hp, ht.label _ hq,hs.intercept _ hp,
    ht.intercept _ hq] using cross_moved (sep (s.label p.1) (t.label p.2)) (s.intercept p.1) (t.intercept p.2) y
theorem tag_reindex (hs : Move m y s s' e) (ht : Move k y t t' d)
    {p : NamePair} (hp : p.1 ∈ s.active) (hq : p.2 ∈ t.active) :
    tag s' t' ((e.prodCongr d) p) = tag s t p := by
  simp [tag,hs.label _ hp,ht.label _ hq,hs.mark _ hp,ht.mark _ hq]
theorem hits_reindex (hs : Move m y s s' e) (ht : Move k y t t' d) (sep : ∀ a b, m a ≠ k b)
    (p : NamePair) : (e.prodCongr d) p ∈ hits s' t' m k 0 ↔ p ∈ hits s t m k y := by
  change e p.1 ∈ _ ∧ d p.2 ∈ _ ∧ _ - 0 ∈ _ ↔ _
  rw [hs.active,ht.active,sub_zero]
  exact and_congr_right fun hp ↦ and_congr_right fun hq ↦ by rw [pos_reindex hs ht sep hp hq]
theorem mem_visible {a b : Finset ℕ} {p : NamePair} :
    p ∈ (cloud s t a b m k).visible unitWindow y ↔
      p.1 ∈ a ∧ p.2 ∈ b ∧ pos s t m k p - y ∈ unitWindow := by
  classical
  rw [Crossings.visible, Finset.mem_filter]
  change (p ∈ a ×ˢ b ∧ _) ↔ _
  rw [Finset.mem_product]
  exact and_assoc
variable {R M : ℝ} {x : Plane} {a b : Finset ℕ}
theorem full_visible (ha : Slab s R a) (hb : Slab t R b) (hR : 0 ≤ R)
    (hm : ∀ i ∈ s.active, |m (s.label i)| ≤ M) (hk : ∀ i ∈ t.active, |k (t.label i)| ≤ M)
    (sep : ∀ a b, m a ≠ k b) (hx : Safe M R x) (p : NamePair) :
    p ∈ (cloud s t a b m k).visible unitWindow (R • x) ↔ p ∈ hits s t m k (R • x) := by
  rw [mem_visible]; constructor
  · rintro ⟨h1,h2,h3⟩; exact ⟨((ha _).mp h1).1,((hb _).mp h2).1,h3⟩
  · rintro ⟨h1,h2,h3⟩
    refine ⟨(ha _).mpr ⟨h1,?_⟩,(hb _).mpr ⟨h2,?_⟩,h3⟩
    · simpa only [pos,offset_cross_left] using source_offset (hm _ h1) hR hx h3
    · simpa only [pos,offset_cross_right (sep _ _)] using source_offset (hk _ h2) hR hx h3
theorem map_full_visible (hs : Move m (R • x) s s' e) (ht : Move k (R • x) t t' d)
    (ha : Slab s R a) (hb : Slab t R b) (hR : 0 ≤ R)
    (hm : ∀ i ∈ s.active, |m (s.label i)| ≤ M) (hk : ∀ i ∈ t.active, |k (t.label i)| ≤ M)
    (sep : ∀ a b, m a ≠ k b) (hx : Safe M R x) :
    (↑(((cloud s t a b m k).visible unitWindow (R • x)).map (e.prodCongr d).toEmbedding) : Set NamePair) =
      hits s' t' m k 0 := by
  ext q; obtain ⟨p,rfl⟩ := (e.prodCongr d).surjective q
  simpa only [Finset.mem_coe,Finset.mem_map_equiv,hits_reindex hs ht sep,Equiv.symm_apply_apply] using
    full_visible ha hb hR hm hk sep hx p
theorem local_eq_visible {W : Type*} [AddCommMonoid W] [TopologicalSpace W]
    (hs : Move m (R • x) s s' e) (ht : Move k (R • x) t t' d) (ha : Slab s R a) (hb : Slab t R b)
    (hR : 0 ≤ R) (hm : ∀ i ∈ s.active, |m (s.label i)| ≤ M) (hk : ∀ i ∈ t.active, |k (t.label i)| ≤ M)
    (sep : ∀ a b, m a ≠ k b) (hx : Safe M R x) (f : Tag A B U V → W) :
    localRead s' t' m k f = ∑ p ∈ (cloud s t a b m k).visible unitWindow (R • x), f (tag s t p) := by
  classical
  let v := (cloud s t a b m k).visible unitWindow (R • x)
  have he := map_full_visible hs ht ha hb hR hm hk sep hx
  unfold localRead
  rw [← he,tsum_eq_sum (s := v.map (e.prodCongr d).toEmbedding) (fun q hq ↦ Set.indicator_of_notMem hq _),Finset.sum_map]
  apply Finset.sum_congr rfl; intro p hp
  rw [Set.indicator_of_mem (Finset.mem_map_of_mem _ hp)]
  have hp' := (full_visible ha hb hR hm hk sep hx p).mp hp
  exact congrArg f (tag_reindex hs ht hp'.1 hp'.2.1)
end Reindex
section Borel
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace U] [MeasurableSpace V]
structure BorelNames (s : Ω → Names A U) : Prop where
  active : ∀ i, MeasurableSet {ω | i ∈ (s ω).active}
  label : ∀ i, Measurable (fun ω ↦ (s ω).label i)
  intercept : ∀ i, Measurable (fun ω ↦ (s ω).intercept i)
  mark : ∀ i, Measurable (fun ω ↦ (s ω).mark i)
theorem measurable_localRead {s : Ω → Names A U} {t : Ω → Names B V} (hs : BorelNames s) (ht : BorelNames t)
    {m : A → ℝ} {k : B → ℝ} (hm : Measurable m) (hk : Measurable k)
    {f : Ω → Tag A B U V → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun ω ↦ localRead (s ω) (t ω) m k (f ω) := by
  apply Measurable.tsum; intro p
  change Measurable ({ω | p ∈ hits (s ω) (t ω) m k 0}.indicator (fun ω ↦ f ω (tag (s ω) (t ω) p)))
  apply Measurable.indicator (hf.comp (measurable_id.prodMk (((hs.label _).prodMk
    (ht.label _)).prodMk ((hs.mark _).prodMk (ht.mark _)))))
  apply (hs.active _).inter ((ht.active _).inter _)
  exact measurableSet_unitWindow.preimage ((measurable_cross.comp (((hm.comp (hs.label _)).prodMk
    (hs.intercept _)).prodMk ((hk.comp (ht.label _)).prodMk (ht.intercept _)))).sub measurable_const)
end Borel
end Erdos101.PairAperture
