import Submission.Light.PLCensusShape
import Submission.Light.PLShort
import Submission.Light.PLProjection

/-! # Extension upper counts from an arbitrary nonempty pinned part -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance growthFunDecEq {α β : Type} : DecidableEq (α → β) := fun _ _ => propDecidable _

/-- Reachability, as the one-new-position condition needed by counting. -/
def Linked {P : Type} (A : Finset P) (R : P→P→Prop) := ∀ D⊆A, D.Nonempty → D≠A →
  ∃ x∈A, x∉D ∧ ∃ y∈D, R y x

/-- At each new position record a neighbour index, not an arbitrary vertex.
No injectivity or acyclicity of the maps is needed for these uppers. -/
theorem extend_upper {P V M : Type} [Fintype V] {G : SimpleGraph V} {Δ : ℕ} (deg : ∀ v, G.degree v≤Δ)
    {A : Finset P} {R : P→P→Prop} (conn : Linked A R) (S : Finset M) (val : M→P→V)
    (edge : ∀ m∈S, ∀ x∈A, ∀ y∈A, R x y → G.Adj (val m x) (val m y))
    (sep : ∀ r∈S, ∀ s∈S, (∀ x∈A, val r x=val s x) → r=s)
    (D : Finset P) (hD : D⊆A) (nonempty : D.Nonempty)
    (agree : ∀ r∈S, ∀ s∈S, ∀ x∈D, val r x=val s x) : S.card≤Δ^(A.card-D.card) := by
  induction eq : A.card-D.card using Nat.strong_induction_on generalizing D S with
  | h n ih =>
    by_cases he : D=A
    · subst D; simp at eq; rw [← eq,pow_zero]; exact card_le_one.mpr (fun r hr s hs => sep r hr s hs (agree r hr s hs))
    obtain ⟨x,hx,hxD,y,hy,hr⟩ := conn D hD nonempty he
    rcases S.eq_empty_or_nonempty with rfl|⟨r,h₀⟩
    · simp
    let k m := val m x
    have himg : S.image k ⊆ G.neighborFinset (val r y) := by
      intro v hv; obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
      exact (G.mem_neighborFinset ..).mpr ((agree m hm r h₀ y hy) ▸ (edge m hm _ (hD hy) _ hx hr))
    have hsize := (card_le_card himg).trans (by simpa only [SimpleGraph.card_neighborFinset_eq_degree] using deg (val r y))
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hD,he⟩)
    have hh := card_insert_of_notMem hxD
    have fibres z : (slice S k z).card ≤ Δ^(n-1) := by
      apply ih (n-1) (by omega) _ (fun m hm => edge m (mem_slice.mp hm).1) (fun a ha b hb => sep a (mem_slice.mp ha).1 b (mem_slice.mp hb).1)
        (insert x D) (insert_subset hx hD) (insert_nonempty ..) _ (by omega)
      intro a ha b hb v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact (mem_slice.mp ha).2.trans (mem_slice.mp hb).2.symm
      · exact agree a (mem_slice.mp ha).1 b (mem_slice.mp hb).1 _ hv
    calc S.card ≤ _ := card_le_fibres S k (fun z _ => fibres z)
         _ ≤ Δ*Δ^(n-1) := Nat.mul_le_mul_right _ hsize
         _ = Δ^n := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤n)]

/-- When all points in D have the same membership status as all adjacent
points, descend to the first hub. Hence a proper, nonempty D always has an
edge crossing to a new position, even when D does not contain the first hub. -/
theorem linked_page {T : Page} (hk : 2≤T.k) : Linked T.vertices (Touch T) := by
  have par {x : Pos} (hv : x∈T.vertices) (hn : x≠.hub T.lo) : Touch T (parent T x) x := by
    have link l (hl : l∈T.links) j (hj : j<T.k) : (l.atPos T.k j,l.atPos T.k (j+1))∈T.edges := mem_union_right _
      (mem_biUnion.mpr ⟨l,hl,mem_image_of_mem _ (mem_range.mpr hj)⟩)
    apply Or.inl
    cases x with
    | hub i =>
      have hi := mem_Ico.mp ((has_hub ..).mp hv); have hne : i≠T.lo := by simpa using hn
      have hl : Link.spine (i-1)∈T.links := (has_spine ..).mpr ⟨by omega,by omega⟩
      simpa [parent,Nat.sub_add_cancel (by omega : 1 ≤ i),Nat.sub_add_cancel (by omega : 1≤T.k),at_last _ (by omega : 0<T.k)] using link _ hl (T.k-1) (by omega)
    | direct i => exact mem_union_left _ (mem_image_of_mem _ ((has_direct ..).mp hv))
    | tip i j =>
      have hl := (has_arm T i j).mpr ((has_tip ..).mp hv)
      simpa [parent,Nat.sub_add_cancel (by omega : 1≤T.k),at_last _ (by omega : 0<T.k)] using link _ hl (T.k-1) (by omega)
    | mid l s => obtain ⟨hl,h₁,h₂⟩ := (has_mid ..).mp hv; simpa [parent,Nat.sub_add_cancel h₁,Link.atPos,show s≠0 by omega,h₂.ne] using link _ hl (s-1) (by omega)
  intro D hD hne he; by_contra! hn
  have same x (hx : x∈T.vertices) : x∈D ↔ Pos.hub T.lo∈D := by
    induction eq : depth T x using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases h : x=.hub T.lo
      · rw [h]
      obtain ⟨hv,hlt⟩ := parent_earlier hk hx h
      have hh := ih _ (by omega : depth T (parent T x) < n) _ hv rfl
      have ha := par hx h
      apply Iff.trans _ hh; constructor
      · intro mem; by_contra hp; exact hn _ hv hp x mem ha.symm
      · intro mem; by_contra hp; exact hn _ hx hp _ mem ha
  obtain ⟨y,hy⟩ := hne
  exact he (Subset.antisymm hD (fun x hx => (same x hx).mpr ((same y (hD hy)).mp hy)))

/-- Counts extensions of an actual foot. In particular the support libraries
only need to certify the number of positions, not supply a new count for each
of the cases in the finite catalogue. -/
theorem foot_extensions {T : Page} {h : T.lo<T.hi} (hk : 2≤T.k) {i : Pin T} (W : Foot T i)
    (size : W.f+1≤W.dom.card) {K : ℕ} (w : Host K) (y : W.dom→Fin w.n) :
    (slice (pages T h w) W.proj y).card ≤ (K*w.d)^(T.e-W.f) := by
  let S := slice (pages T h w) W.proj y
  have exp := size_page h (by omega : 0<T.k)
  have bound := extend_upper w.deg (linked_page hk) S (read h) (by
    intro f hf x _ y _ ht; have H := (mem_pages.mp (mem_slice.mp hf).1).2.1
    rcases ht with ht|ht; exacts [H _ ht,(H _ ht).symm]) (by
    intro f _ g _ H; funext x; simpa only [read_on] using H x x.prop) W.dom W.sub (by obtain ⟨x,hx⟩ := W.nonempty; exact ⟨x,(mem_sdiff.mp hx).1⟩) (by
    intro f hf g hg x hx; have H := congrFun ((mem_slice.mp hf).2.trans (mem_slice.mp hg).2.symm) ⟨x,hx⟩
    simpa [read,Foot.proj,W.sub hx] using H)
  -- With no choices (maximum degree zero), the full page already has an edge.
  by_cases hd : 0<K*w.d
  · exact bound.trans (Nat.pow_le_pow_right hd (by omega))
  · have empty : pages T h w=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro f hf
      have hr : T.lo∈T.hubs := mem_Ico.mpr ⟨le_rfl,h⟩
      have ha := (mem_pages.mp hf).2.1 _ (mem_union_left _ (mem_image_of_mem (fun i => (Pos.hub i,Pos.direct i)) hr))
      have he : 0<w.G.degree (read h f (.hub T.lo)) := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨_,(w.G.mem_neighborFinset ..).mpr ha⟩
      have := w.deg (read h f (.hub T.lo)); omega
    simp [empty,slice]

end
end PP.PL
