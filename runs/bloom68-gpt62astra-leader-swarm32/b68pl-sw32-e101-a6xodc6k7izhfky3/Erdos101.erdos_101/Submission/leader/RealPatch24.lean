import Submission.ExternalPatch24
import Submission.Ordered24
import Submission.HereditaryCut3
/-!
# Small real patches for terminal curve exceptions

The dense set selected by the common-curve reduction can be an arbitrary
subset of true events, so its slots need not be horizontally separated.
Combine the separated-rank selector on that event set with the real cutting
bound. Constants here depend only on the retained density.
-/
noncomputable section
namespace Erdos101.RealPatch24
open HereditaryCut Finset Filter
open scoped Classical
variable {V E : Type*} [Fintype V]

/-- Loss in the separation step applied to a post-selection density. -/
def cost (K : ℕ) := K*(2*(4*K+1)^4)

/-- Arbitrary marked dense subset of true quartet lines, already in a chart
with distinct vertex abscissae (no pre-specified ordering of slots). -/
theorem affine_patch (edges : Finset E) (site : V → P) (line : E → L) (pkt : E → Finset V)
    (hx : Function.Injective (fun v => (site v).1)) (hil : Set.InjOn line (edges : Set E))
    (h4 : ∀ e ∈ edges, (pkt e).card = 4)
    (hon : ∀ e ∈ edges, ∀ v ∈ pkt e, On (site v) (line e))
    (pair : ∀ e ∈ edges, ∀ f ∈ edges, ∀ u ∈ pkt e, ∀ v ∈ pkt e, u ∈ pkt f → v ∈ pkt f → u ≠ v → e=f)
    {k K : ℕ} (hK : 0<K) (hn : 4*K ≤ Fintype.card V) (hk : 0<k) (hk' : k ≤ Fintype.card V)
    (hd : (Fintype.card V)^2 ≤ K*edges.card) :
    ∃ T ⊆ edges, ∃ W : Finset V, k^2 ≤ 16*cost K*T.card ∧ W.card ≤ 128*cost K*k ∧ ∀ e ∈ T, pkt e ⊆ W := by
  classical
  let f (x : edges) := line x.1
  have hlin : Function.Injective f := fun x y h => Subtype.ext (hil x.2 y.2 h)
  have hsite : Function.Injective site := fun x y h => hx (congrArg Prod.fst h)
  obtain ⟨G,Z,hG,hsep,hmeet⟩ := OrderedSectors.separatedFourClasses (H := edges) hK hn _ hx
    (fun e => pkt e.1) (fun e => h4 e e.2) (fun {e f u v} he hv he' hv' hne =>
      Subtype.ext (pair e.1 e.2 f.1 f.2 u he v hv he' hv' hne)) (by simpa using hd)
  let S := univ.image site
  let M := G.image f
  let H (i : Fin 4) := (Z i).image site
  have hs : S.card = Fintype.card V := by simp [S,card_image_of_injective _ hsite]
  have hsub (i) : H i ⊆ S := image_mono site (subset_univ _)
  have hsep' : ∀ a ∈ H 0, ∀ c ∈ H 3, a.1 < c.1 := by
    rintro _ ha _ hc
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    exact hsep 0 3 (by decide) v hv w hw
  have hm (e) (he : e ∈ M) (i : Fin 4) : hits (H i) e := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,hpv⟩ := hmeet u hu i
    exact ⟨site v,mem_image_of_mem _ hv,hon u u.2 _ hpv⟩
  have hmd : S.card^2 ≤ cost K * M.card := by
    rw [hs,show M.card = G.card from card_image_of_injective _ hlin]
    exact hd.trans (by simpa [cost,Nat.mul_assoc] using Nat.mul_le_mul_left K hG)
  obtain ⟨T,hT,W,hW,hTbig,hWsmall,hcover⟩ := exists_patch S (H 0) (H 3) M
    (hsub 0) (hsub 3) hsep' (fun e he => ⟨hm _ he 0,hm _ he 3⟩) k (cost K) hk (hs ▸ hk') hmd
  let T' := edges.filter fun e => line e ∈ T
  let W' := univ.filter fun v => site v ∈ W
  have hcard : T.card ≤ T'.card := calc
    _ ≤ (T'.image line).card := card_le_card <| by
      intro e he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (hT he)
      exact mem_image.mpr ⟨p.val,mem_filter.mpr ⟨p.2,he⟩,rfl⟩
    _ ≤ _ := card_image_le
  refine ⟨T',filter_subset ..,W',hTbig.trans (Nat.mul_le_mul_left _ hcard),?_,?_⟩
  · exact (card_le_card_of_injOn site (fun _ hv => (mem_filter.mp hv).2) hsite.injOn).trans hWsmall
  · intro e he v hv
    have H := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,hcover _ H.2 (site v) (mem_image_of_mem _ (mem_univ _)) (hon e H.1 v hv)⟩

/-- Affine collinearity bracket for the supplied raw true realization. -/
def bracket (p q r : ℝ × ℝ) := (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)
def shear (t : ℝ) (p : P) : P := (p.1+t*p.2,p.2)
lemma shear_bracket (t : ℝ) (p q r : P) : bracket (shear t p) (shear t q) (shear t r) = bracket p q r := by
  simp only [bracket,shear]; ring
private lemma abscissa (p : V → P) (hp : Function.Injective p) : ∃ t : ℝ, Function.Injective (fun v => (shear t (p v)).1) := by
  classical
  let C (v : V × V) := ((p v.2).1-(p v.1).1)/((p v.1).2-(p v.2).2)
  obtain ⟨t,ht⟩ := (Set.finite_range C).exists_notMem
  refine ⟨t,fun v w eq => hp ?_⟩
  have hxy : (p v).2 = (p w).2 := by
    by_contra h
    exact ht ⟨(v,w), Eq.symm ((eq_div_iff (sub_ne_zero_of_ne h)).2 (by change _+t*_= _+t*_ at eq; linarith))⟩
  exact Prod.ext (by simpa [shear,hxy] using eq) hxy
omit [Fintype V] in
private lemma choose_two {F : Finset V} (h : F.card=4) : ∃ p ∈ F, ∃ q ∈ F, p≠q := by
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (by omega : 1<F.card)
  exact ⟨p,hp,q,hq,hpq⟩

theorem raw_patch (edges : Finset E) (p : V → P) (hp : Function.Injective p) (pkt : E → Finset V)
    (h4 : ∀ e ∈ edges, (pkt e).card = 4) (hpk : (edges : Set E).InjOn pkt)
    (geom : ∀ e ∈ edges, ∀ u ∈ pkt e, ∀ v ∈ pkt e, u≠v → ∀ w, w ∈ pkt e ↔ bracket (p u) (p v) (p w) = 0)
    {k K : ℕ} (hK : 0<K) (hn : 4*K ≤ Fintype.card V) (hk : 0<k) (hk' : k ≤ Fintype.card V)
    (hd : (Fintype.card V)^2 ≤ K*edges.card) :
    ∃ T ⊆ edges, ∃ W : Finset V, k^2 ≤ 16*cost K*T.card ∧ W.card ≤ 128*cost K*k ∧ ∀ e ∈ T, pkt e ⊆ W := by
  classical
  obtain ⟨s,hs⟩ := abscissa p hp
  let site v := shear s (p v)
  choose u hu v hv huv using fun e : edges => choose_two (h4 e.1 e.2)
  let Δ (e : edges) := (site (v e)).1-(site (u e)).1
  have hnz (e) : Δ e ≠ 0 := sub_ne_zero_of_ne (hs.ne (huv e).symm)
  let m (e : edges) := ((site (v e)).2-(site (u e)).2)/Δ e
  let l (e : edges) : L := (m e,(site (u e)).2 - m e * (site (u e)).1)
  have heq (e : edges) (w : V) : w ∈ pkt e ↔ On (site w) (l e) := by
    rw [geom e e.2 _ (hu e) _ (hv e) (huv e) w, ← shear_bracket s]
    change (Δ e)*((site w).2-(site (u e)).2)-((site w).1-(site (u e)).1)*((site (v e)).2-(site (u e)).2) = 0 ↔
      (site w).2 = ((site (v e)).2-(site (u e)).2)/Δ e*(site w).1 + ((site (u e)).2 - ((site (v e)).2-(site (u e)).2)/Δ e*(site (u e)).1)
    field_simp [hnz]; constructor <;> intro h <;> linarith
  let line (e : E) : L := if h : e ∈ edges then l ⟨e,h⟩ else 0
  have he (e : E) (he : e ∈ edges) (w : V) : w ∈ pkt e ↔ On (site w) (line e) := by
    simp only [line,dif_pos he]; exact heq ⟨e,he⟩ w
  refine affine_patch edges site line pkt hs (fun e he' f hf h => hpk he' hf ?_) h4
    (fun e h w hw => (he _ h _).mp hw) ?_ hK hn hk hk' hd
  · ext w; rw [he e he' w,he f hf w,h]
  · intro e he f hf u hu v hv hue hve huv
    apply hpk he hf
    ext w
    rw [geom e he u hu v hv huv,geom f hf u hue v hve huv]
/-- Combined terminal geometric exception escape after an arbitrary internal
density-preserving thinning. Slot ordering and separation are NOT assumed.
`p` is an actual faithful single-copy planar realization at each spatial
index, while `bad` is any external assignment on the limit row classes. -/
theorem real_escape {I S X : Type*} {A V E : I → Type*} [Fintype S] [∀ i, Fintype (V i)]
    [∀ i, Nonempty (E i)] {U : Ultrafilter I} (H : MotionCommon24.Pts U A X)
    (a : ∀ i, E i → A i) (r : S → ∀ i, E i → V i) (F : ∀ i, Finset (E i))
    (p : ∀ i, V i → P) (pkt : ∀ i, E i → Finset (V i)) {K : ℕ} (hK : 0<K)
    (hn : ∀ m : ℕ, ∀ᶠ i in U, m ≤ Fintype.card (V i))
    (hd : ∀ᶠ i in U, (Fintype.card (V i))^2 ≤ K*(F i).card)
    (hreal : ∀ᶠ i in U, Function.Injective (p i) ∧ ((F i):Set _).InjOn (pkt i) ∧
      ∀ e ∈ F i, (pkt i e).card = 4 ∧ (∀ s, r s i e ∈ pkt i e) ∧
         (∀ v ∈ pkt i e, ∀ w ∈ pkt i e, v≠w → ∀ z, z ∈ pkt i e ↔ bracket (p i v) (p i w) (p i z) = 0))
    (hpair : ∀ᶠ i in U, ∀ s, ((F i):Set (E i)).InjOn fun e => (a i e,r s i e))
    (bad : S → (U : Filter I).Product V → Finset X) (D : ℕ) (hb : ∀ s v, (bad s v).card ≤ D) :
    ∃ e : ∀ i, E i, (∀ᶠ i in U, e i ∈ F i) ∧
      ∀ s, H.p (fun i => a i (e i)) ∉ bad s (ExternalPatch24.ID U (fun i => r s i (e i))) := by
  apply ExternalPatch24.hereditary_escape H a r F (16*cost K) (128*cost K) D _ hpair bad hb
  intro k hk
  filter_upwards [hn (4*K),hn k, hreal, hd] with i hi hi' hr hsize
  obtain ⟨T,hT,W,hE,hW,hHit⟩ := raw_patch (F i) (p i) hr.1 (pkt i) (fun e he => (hr.2.2 _ he).1)
    hr.2.1 (fun e he => (hr.2.2 _ he).2.2) hK hi hk hi' hsize
  refine ⟨T,hT,hE,fun s => (card_le_card ?_).trans hW⟩
  intro v hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp hv
  exact hHit _ he ((hr.2.2 _ (hT he)).2.1 s)
end Erdos101.RealPatch24
