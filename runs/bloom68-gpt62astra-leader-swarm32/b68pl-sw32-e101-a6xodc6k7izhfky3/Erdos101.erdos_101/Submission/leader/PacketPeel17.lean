import Submission.WebPeel17
import Submission.CapacityTail5

/-! From protected near-models in complex three-packet charts to dense
exact subwebs. The packing dichotomy is applied to actual finite site
catalogs, not postulated as an axiom or needed as a hypothesis. -/
namespace Erdos101.WebPeel17
noncomputable section
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
universe u v w
variable {R : Type u} {E : R → Type v} {P : (r : R) → Fin 4 → Type w}
variable [∀ r, Fintype (E r)] [∀ r i, Fintype (P r i)] (D : Roots E P)

/-- Slope-sector separation for all four roles; no lower quantitative
bound is needed for pairs involving the fourth. -/
def Apart : Prop := ∀ r (p q : Σ i, P r i), p.1 ≠ q.1 → ∀ a ∈ D.K r p, ∀ b ∈ D.K r q, a ≠ b

/-- Three of the four protected slots have bounded transverse slopes
in disks of radius `ε`. The centers of these three disks may depend on
the root, but `K` is uniform across the class. Slots use Sigma tags to
retain the identity of the original sites across subpatterns. -/
def Three (K ε : ℝ) : Prop := ∀ r, ∃ τ : Fin 3 → ℂ,
    (∀ i (p : Σ j, P r j), p.1=i.castSucc → ∀ z ∈ D.K r p, ‖z‖≤K ∧ ‖z-τ i‖≤ε) ∧
    (∀ i j : Fin 3, i≠j → ∀ (p q : Σ k, P r k), p.1=i.castSucc → q.1=j.castSucc →
      ∀ a ∈ D.K r p, ∀ b ∈ D.K r q, 1≤K*‖a-b‖) ∧
    (∀ i, ‖τ i‖≤K) ∧ ∀ i j, i≠j → 1≤K*‖τ i-τ j‖

private def tag (x : Node E) (i : Fin 4) : (labels D x i) ↪ Σ j, P x.root j :=
  ⟨fun p => ⟨i,p⟩,fun _ _ h => Subtype.ext (by simpa only [Sigma.mk.inj_iff, heq_iff_eq, true_and] using h)⟩

private def host (x : Node E) (i : Fin 4) := univ.map (tag D x i)
private def boxes (x : Node E) (i : Fin 4) (z : covered D x) := (bin D x i z).map (tag D x i)

private lemma hit_box (x : Node E) (i : Fin 4) (z : covered D x) (p : Σ j, P x.root j)
    (hp : p ∈ boxes D x i z) : p.1=i ∧ z.val.2=(layout D x).slope p*z.val.1+(layout D x).offset p := by
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
  exact ⟨rfl,(mem_filter.mp hq).2⟩

private def packing (x : Node E) (big : 2 ≤ x.marks.card) (sep : Apart D) :
    Capacity.Packing (Σ i, P x.root i) (covered D x) where
  host := host D x
  bin := boxes D x
  host_ne i := ⟨_,mem_map.mpr ⟨atSlot D x i ⟨x.ne.choose,x.ne.choose_spec⟩,mem_univ _,rfl⟩⟩
  bin_ne i z := by
    obtain ⟨e,_,he⟩ := mem_image.mp z.property
    exact ⟨_,mem_map.mpr ⟨atSlot D x i e, he ▸ bin_hit D x i e,rfl⟩⟩
  sub i z := Finset.map_subset_map.2 (subset_univ _)
  uniq := by
    intro i j hij z w p q pz qz pw qw
    obtain ⟨pi,a⟩ := hit_box D x i z p pz
    obtain ⟨qj,b⟩ := hit_box D x j z q qz
    have c := (hit_box D x i w p pw).2
    have d := (hit_box D x j w q qw).2
    let L := layout D x
    have hn : L.slope p ≠ L.slope q := sep x.root p q (by rwa [pi,qj]) _ (L.sector big p) _ (L.sector big q)
    have eq : (L.slope p-L.slope q)*(z.val.1-w.val.1)=0 := by dsimp [L]; linear_combination -a+b+c-d
    have he := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hn))
    exact Subtype.ext (Prod.ext he (by simp [a,c,he]))

private lemma packing_volume (x : Node E) (big : 2 ≤ x.marks.card) (sep : Apart D) :
    Capacity.volume (packing D x big sep).host = vol D x := by
  simp only [packing,Capacity.volume,host,card_map,card_univ,Fintype.card_coe,vol,Nat.cast_prod]

private lemma packing_cap (x : Node E) (big : 2 ≤ x.marks.card) (sep : Apart D) (z : covered D x) :
    (packing D x big sep).cap z = capacity D x z := by
  simp only [packing,Capacity.Packing.cap,Capacity.volume,boxes,card_map,capacity,Nat.cast_prod]

private lemma pack_geometry (x : Node E) (big : 2 ≤ x.marks.card) (sep : Apart D) {K ε : ℝ}
    (h : Three D K ε) : (packing D x big sep).Geometry K ε := by
  obtain ⟨τ,near,far,tK,tSep⟩ := h x.root
  let L := layout D x
  refine ⟨fun c => -c.val.1, fun c => c.val.2,fun _ => L.slope,fun _ => L.offset,τ,?_,?_,?_,?_,tK,tSep,?_⟩
  · intro c d hh; apply Subtype.ext; apply Prod.ext
    · exact neg_injective (congrArg Prod.fst hh)
    · exact (show ((-c.val.1,c.val.2) : ℂ × ℂ).2 = ((-d.val.1,d.val.2) : ℂ × ℂ).2 from congrArg Prod.snd hh)
  · intro c i p hp
    have hh := (hit_box D x i.castSucc c p hp).2
    dsimp [L]; linear_combination -hh
  · intro c i p hp
    exact (near i p (hit_box D x i.castSucc c p hp).1 _ (L.sector big p)).1
  · intro c i j hij p hp q hq
    exact far i j hij p q (hit_box D x _ c p hp).1 (hit_box D x _ c q hq).1 _ (L.sector big _) _ (L.sector big _)
  · intro c i p hp
    exact (near i p (hit_box D x i.castSucc c p hp).1 _ (L.sector big p)).2

/-- Any one slot of marked slopes can in particular be forced to a
single exact complex value via the `fixed` and `target` fields of `Roots`.
The other three need only stay in disks of the one uniform width chosen
here, not go to single values. For any prescribed `K` and arbitrarily
large nearly realizable primary webs, the output preserves original
marked events, has injective distinct secondary sites within each slot,
and distinct secondary marked centers. -/
theorem exact_of_three (K : ℝ) (hK : 1 ≤ K) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {R : Type u} {E : R → Type v} {P : (r : R) → Fin 4 → Type w}
      [∀ r, Fintype (E r)] [∀ r i, Fintype (P r i)] (D : Roots E P),
    Apart D → Three D K ε → ∀ δ : ℝ, 0 < δ →
    (∀ n : ℕ, ∃ r : R, n ≤ Fintype.card (E r) ∧
      δ*Real.sqrt ((∏ i, Fintype.card (P r i) : ℕ) : ℝ) ≤ Fintype.card (E r)) →
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, ∃ x : Node E, n ≤ x.marks.card ∧
         Nonempty (Exact D x) ∧ ∀ i, κ*((labels D x i).card:ℝ)^2 ≤ x.marks.card := by
  obtain ⟨ε,hε,H⟩ := Capacity.Packing.saturated_split.{w,0} K hK
  refine ⟨ε,hε,?_⟩
  intro R E P _ _ D sep tri δ hd roots
  obtain ⟨θ,hθ,hθ1,Q⟩ := H δ hd
  apply exact_patches D hd hθ hθ1 (grow_of_root D hd.le roots)
  intro x big mass
  let f (z : covered D x) := (slice D x z).card
  have total : ∑ z, f z = x.marks.card := by simpa only [child_count] using child_partition D x
  have cap (z : covered D x) : (f z : ℝ) ≤ (packing D x big sep).cap z := by
    rw [packing_cap]; change ((slice D x z).card : ℝ) ≤ _; rw [← child_count]
    exact (count_le D _).trans ((children D).vol_le x z)
  have lt (z : covered D x) : f z < ∑ w, f w := by
    rw [total]; simpa only [child_count] using child_smaller D x big z
  have M := Q (packing D x big sep) (pack_geometry D x big sep tri) f cap lt
  simp only [total,packing_volume,packing_cap] at M
  rcases M mass with yes | ⟨z,_,e,h0,h1,hW,hM⟩
  · exact Or.inl yes
  · exact Or.inr ⟨z,e,h0,h1,hW,hM⟩

end
end Erdos101.WebPeel17
