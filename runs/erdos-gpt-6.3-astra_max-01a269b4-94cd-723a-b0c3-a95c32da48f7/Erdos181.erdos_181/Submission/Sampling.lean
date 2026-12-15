import Submission.Trial

/-!
# A bipartite embedding lemma

The inputs are a trial and quantitative bounds on the likelihoods, supports,
exception probabilities and the local neighbourhood sizes. No independence of
neighbourhoods that share pilot labels is assumed.
-/

noncomputable section
namespace Erdos181.Trial
open Finset Function Law

variable {A I X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq I] [DecidableEq X] [DecidableEq Y]
    [Fintype A] [Fintype I] [Nonempty X] [Nonempty Y]
    {n : ℕ} (t : Trial A I X Y n)

/-- Sites that share at least one input. -/
def near (v : A) : Finset A := {u | ∃ i ∈ t.needs v, i ∈ t.needs u}

omit [DecidableEq X] [DecidableEq Y] [Fintype A] [Fintype I] in
lemma local_record (v : A) (a b : Seeds A I X Y)
    (hp : ∀ i ∈ t.needs v, a.1 i = b.1 i)
    (hx : ∀ i ∈ t.sites v, a.2.1 i = b.2.1 i) (hy : a.2.2 v = b.2.2 v) :
    record (fun i w ↦ t.sampleX w i) (fun i w ↦ t.sampleY w i) t.bad v a =
    record (fun i w ↦ t.sampleX w i) (fun i w ↦ t.sampleY w i) t.bad v b := by
  have hr : ∀ i ∈ t.sites v, t.sampleX a i = t.sampleX b i := by
    intro i hi
    have he : mask (t.scope i) a.1 = mask (t.scope i) b.1 :=
      mask_eq fun j hj ↦ hp j (t.scope_needed hi hj)
    simp only [sampleX, hx i hi, he]
  have hc : t.sampleY a v = t.sampleY b v := by
    simp only [sampleY, hy, mask_eq hp, mask_eq hr]
  have he := t.column_congr v hp hr
  simp only [record, bad, failure, he, hr _ (t.self_site v), hr _ (t.nbr_site v _), hc]

lemma separates : Separates t.law
    (record (fun i w ↦ t.sampleX w i) (fun i w ↦ t.sampleY w i) t.bad) t.near := by
  intro u v
  let ks := t.needs u ∪ t.needs v
  let vs := t.sites u ∪ t.sites v
  let p := Cut.coord (fun _ : I ↦ t.prior) ks
  let q := Cut.coord (fun a ↦ pi <| t.row a) vs
  let r := Cut.coord (fun a ↦ pi fun c : (I → Y) × (A → X) ↦ t.column a c.1 c.2) vs
  refine ⟨p.pair (q.pair r), ?_, ?_⟩
  · intro w hw a b
    have hk : t.needs w ⊆ ks := by rcases hw with rfl|rfl <;> simp [ks]
    have hv : t.sites w ⊆ vs := by rcases hw with rfl|rfl <;> simp [vs]
    exact t.local_record _ _ _ (fun _ hi ↦ if_pos (hk hi)) (fun _ hi ↦ if_pos (hv hi))
      (if_pos (hv (t.self_site w)))
  · intro w hu hv a b
    have hk (i : I) (hi : i ∈ t.needs w) : i ∉ ks := by
      intro hh
      rcases mem_union.mp hh with h | h
      · exact hu (mem_filter.mpr ⟨mem_univ _, i, h, hi⟩)
      · exact hv (mem_filter.mpr ⟨mem_univ _, i, h, hi⟩)
    have hl (i : A) (hi : i ∈ t.sites w) : i ∉ vs := by
      intro hh
      apply hk _ (t.key_needed hi)
      exact mem_union.mpr <| (mem_union.mp hh).imp (t.key_needed) (t.key_needed)
    exact t.local_record _ _ _ (fun _ hi ↦ if_neg (hk _ hi)) (fun _ hi ↦ if_neg (hl _ hi))
      (if_neg (hl _ (t.self_site w)))

lemma sampleY_law (v : A) (y : Y) : t.law.P (fun w ↦ t.sampleY w v = y) = t.prior.mass y := by
  unfold P
  rw [sample t (fun _ _ b ↦ ind (b v = y))]
  have hy (z : I → Y) (a : A → X) : (t.cols z a).E (fun b ↦ ind (b v = y)) =
      (t.column v z a).E (fun c ↦ ind (c = y)) :=
    E_eval (fun i ↦ t.column i z a) v (fun c ↦ ind (c = y))
  simp only [hy]
  rw [col_output t v (fun c _ ↦ ind (c = y))]
  simp only [E_const]
  rw [pilots, E_eval _ (t.key v) (fun c ↦ ind (c = y))]
  exact P_eq _ _

lemma sampleX_collision (r : ℝ) (hr : ∀ v z x, (t.row v z).mass x ≤ r)
    {u v : A} (h : u ≠ v) : t.law.P (fun w ↦ t.sampleX w u = t.sampleX w v) ≤ r := by
  unfold P
  rw [sample t (fun _ a _ ↦ ind (a u = a v))]
  simp only [E_const]
  apply E_bound
  intro z
  rw [show (t.rows z).E (fun a ↦ ind (a u = a v)) = _ from
    P_two (fun i ↦ t.row i z) u v h (fun a b ↦ a = b)]
  refine E_bound fun x ↦ ?_
  rw [P_congr (q := fun a ↦ a = x) (fun _ ↦ eq_comm), P_eq]
  exact hr _ _ _

lemma sampleY_collision (hh : 0 ≤ t.h) {u v : A} (h : u ≠ v) :
    t.law.P (fun w ↦ ¬t.bad u w ∧ t.sampleY w u = t.sampleY w v) ≤ t.h := by
  unfold P bad
  rw [sample t (fun z a b ↦ ind (¬t.failure u z a (b u) ∧ b u = b v))]
  refine E_bound fun z ↦ E_bound fun a ↦ ?_
  rw [show (t.cols z a).E (fun b ↦ ind (¬t.failure u z a (b u) ∧ b u = b v)) = _ from
    P_two (fun i ↦ t.column i z a) v u h.symm (fun c b ↦ ¬t.failure u z a b ∧ b = c)]
  apply E_bound
  intro c
  by_cases hc : t.failure u z a c
  · have hz : (fun b ↦ ¬t.failure u z a b ∧ b = c) = (fun _ ↦ False) := by
      ext b
      simp; grind
    rwa [hz, P_false]
  · have h₁ : (t.column u z a).mass c ≤ t.h := le_of_not_gt fun q ↦ hc (.inr q)
    exact (P_mono fun _ h ↦ h.2).trans ((P_eq _ _).le.trans h₁)

lemma sample_bad (v : A) (good : (I → Y) → Prop)
    (ref : (I → Y) → Law (Fin n → X)) (M L : ℝ) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hh : 0 < t.h) (hμ : ∀ y, t.prior.mass y ≤ M)
    (hview : ∀ z y, good (update z (t.key v) y) → ∀ x,
      (t.view v z y).mass x ≤ L * (ref z).mass x)
    (hrel : ∀ z y, good (update z (t.key v) y) → ∀ x,
      0 < (t.view v z y).mass x → ∀ j, t.rel (x j) y) :
    t.law.P (t.bad v) ≤ t.pilots.P (fun z ↦ ¬good z) + M * L / t.h := by
  unfold P bad
  rw [sample t (fun z a b ↦ ind (t.failure v z a (b v)))]
  have hc (z : I → Y) (a : A → X) :
      (t.cols z a).E (fun b ↦ ind (t.failure v z a (b v))) =
      (t.column v z a).P (t.failure v z a) :=
    E_eval (fun i ↦ t.column i z a) v (fun y ↦ ind (t.failure v z a y))
  simp only [hc]
  unfold pilots
  rw [E_resample _ (t.key v), E_resample (g := fun z ↦ ind (¬good z)) _ (t.key v)]
  conv_rhs => rhs; rw [← (pi fun _ : I ↦ t.prior).E_const (M * L / t.h)]
  rw [← E_add]
  apply E_le
  intro z
  have hv (a : Y) : t.view v (update z (t.key v) a) = t.view v z := by
    funext b
    simp only [view, update_idem]
  refine le_trans (le_of_eq ?_) <| post_bound t.prior (t.view v z) (ref z)
    (fun a ↦ good (update z (t.key v) a)) (fun a x ↦ ∀ j, t.rel (x j) a)
    M L t.h hm hl hh hμ (hview z) (hrel z)
  apply E_congr
  intro a
  unfold failure
  simp only [column, hv]
  exact E_restrict (fun i ↦ t.row i (update z (t.key v) a)) (t.nbr v) (fun x ↦
    (post t.prior (t.view v z) x).P (fun y ↦
      (¬∀ j, t.rel (x j) y) ∨ t.h < (post t.prior (t.view v z) x).mass y))

/-- The grouping and likelihood criterion. -/
theorem exists_assignment
    (good : A → (I → Y) → Prop) (ref : A → (I → Y) → Law (Fin n → X))
    (D : ℕ) (hD : ∀ v, #(t.near v) ≤ D)
    (p r M L : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hh : 0 < t.h) (hμ : ∀ y, t.prior.mass y ≤ M)
    (hx : ∀ v z x, (t.row v z).mass x ≤ r)
    (hgood : ∀ v, t.pilots.P (fun z ↦ ¬good v z) ≤ p)
    (hview : ∀ v z y, good v (update z (t.key v) y) → ∀ x,
      (t.view v z y).mass x ≤ L * (ref v z).mass x)
    (hrel : ∀ v z y, good v (update z (t.key v) y) → ∀ x,
      0 < (t.view v z y).mass x → ∀ j, t.rel (x j) y)
    (hsmall : 16 * D * ((p + M*L/t.h) + D * (r + t.h) + Fintype.card A * (r + M)) ≤ 1) :
    ∃ (a : A ↪ X) (b : A ↪ Y), ∀ v j, t.rel (a (t.nbr v j)) (b v) := by
  have hnear (i : A) : i ∈ t.near i := mem_filter.mpr ⟨mem_univ _, t.key i,
    t.key_needed (t.self_site _), t.key_needed (t.self_site _)⟩
  have hb v := (t.sample_bad v (good v) (ref v) M L hm hl hh hμ (hview v) (hrel v)).trans
    (add_le_add (hgood v) le_rfl)
  obtain ⟨w,hw,ha,hb'⟩ := avoid_collisions t.law (fun i w ↦ t.sampleX w i)
    (fun i w ↦ t.sampleY w i) t.bad t.near hnear t.separates D hD (p + M*L/t.h) r t.h M
    (by positivity) hr hh.le hm hb (fun _ _ ↦ t.sampleX_collision r hx)
    (fun _ _ ↦ t.sampleY_collision hh.le) (fun i y ↦ (t.sampleY_law i y).le.trans (hμ y)) hsmall
  exact ⟨⟨_,ha⟩,⟨_,hb'⟩,fun v ↦ not_not.mp fun h ↦ hw v (.inl h)⟩

end Erdos181.Trial
