import Submission.Chain.Contract
import Submission.TuranCone.Pattern

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Number roots, private vertices, and stored edges separately. `read` and
`number` are inverse on the listed vertices; edge orientation is only storage. -/
namespace SC
open Finset TuranLower TuranCone SimpleGraph
open scoped Classical Sym2
noncomputable section

namespace Form

/-- The requirements on a labelled edge list to present an independent-root pattern. -/
structure Listed (P : Form) : Prop where
  valid : P.Valid
  noReverse : ∀ {x y}, (x,y) ∈ P.edges → (y,x) ∉ P.edges
  independent : ∀ {x y}, x ∈ P.roots → y ∈ P.roots → ¬ P.Join x y

abbrev Numbers (P : Form) := BaseVert P.roots.card P.inner.card

/-- The original label, in either numbering. -/
def read (P : Form) : P.Numbers → ℕ := Sum.elim
  (fun r ↦ (P.roots.equivFin.symm r).val) (fun a ↦ (P.inner.equivFin.symm a).val)

lemma read_root (P : Form) (r) : P.read (.inl r) ∈ P.roots := (P.roots.equivFin.symm r).prop
lemma read_inner (P : Form) (a) : P.read (.inr a) ∈ P.inner := (P.inner.equivFin.symm a).prop
lemma read_mem {P : Form} (h : P.Valid) (u : P.Numbers) : P.read u ∈ P.verts := by
  cases u with
  | inl r => exact h.1 (P.read_root r)
  | inr a => exact (mem_sdiff.mp (P.read_inner a)).1

lemma read_injective (P : Form) : Function.Injective P.read := by
  rintro (r|a) (s|b) h
  · exact congrArg Sum.inl (P.roots.equivFin.symm.injective (Subtype.ext h))
  · exact False.elim ((mem_sdiff.mp (P.read_inner b)).2 (h ▸ P.read_root r))
  · exact False.elim ((mem_sdiff.mp (P.read_inner a)).2 (h.symm ▸ P.read_root s))
  · exact congrArg Sum.inr (P.inner.equivFin.symm.injective (Subtype.ext h))

/-- The unique number of the original label. -/
def number (P : Form) (x : ℕ) (hx : x ∈ P.verts) : P.Numbers :=
  if hr : x ∈ P.roots then .inl (P.roots.equivFin ⟨x,hr⟩)
  else .inr (P.inner.equivFin ⟨x,mem_sdiff.mpr ⟨hx,hr⟩⟩)

@[simp] lemma read_number (P : Form) (x) (hx) : P.read (P.number x hx) = x := by
  unfold number; split <;> simp [read]
@[simp] lemma number_read {P : Form} (v : P.Numbers) (hx : P.read v ∈ P.verts) :
    P.number (P.read v) hx = v := P.read_injective (P.read_number ..)

/-- List the given stored edges, not an undirected quotient with a potentially different count. -/
def namedEdge (P : Form) (i : Fin P.edges.card) : ℕ × ℕ := (P.edges.equivFin.symm i).val
lemma namedEdge_mem (P : Form) (i) : P.namedEdge i ∈ P.edges := (P.edges.equivFin.symm i).prop
lemma namedEdge_injective (P : Form) : Function.Injective P.namedEdge :=
  fun _ _ h ↦ P.edges.equivFin.symm.injective (Subtype.ext h)

def src {P : Form} (h : P.Valid) (i) := P.number (P.namedEdge i).1 (h.2 _ (P.namedEdge_mem i)).1
def dst {P : Form} (h : P.Valid) (i) := P.number (P.namedEdge i).2 (h.2 _ (P.namedEdge_mem i)).2.1
@[simp] lemma read_src {P : Form} (h : P.Valid) (i) : P.read (src h i) = (P.namedEdge i).1 := P.read_number ..
@[simp] lemma read_dst {P : Form} (h : P.Valid) (i) : P.read (dst h i) = (P.namedEdge i).2 := P.read_number ..

/-- The numbered ordinary template of the form. -/
def numbered {P : Form} (L : P.Listed) : Pattern P.roots.card P.inner.card P.edges.card where
  src := src L.valid
  dst := dst L.valid
  loopFree i h := by
    have he := congrArg P.read h; simp only [read_src,read_dst] at he
    exact (L.valid.2 _ (P.namedEdge_mem i)).2.2 (congrArg P.side he)
  simple := by
    intro i j he
    rcases Sym2.eq_iff.mp he with ⟨hs,hd⟩|⟨hs,hd⟩ <;>
      have h₁ := congrArg P.read hs <;> have h₂ := congrArg P.read hd <;>
      simp only [read_src,read_dst] at h₁ h₂
    · exact P.namedEdge_injective (Prod.ext h₁ h₂)
    · have e : P.namedEdge j = ((P.namedEdge i).2,(P.namedEdge i).1) := Prod.ext h₂.symm h₁.symm
      exact False.elim (L.noReverse (P.namedEdge_mem i) (e ▸ P.namedEdge_mem j))
  touchesFree i := by
    cases hs : src L.valid i with
    | inr a => exact ⟨a,.inl rfl⟩
    | inl r =>
      cases hd : dst L.valid i with
      | inr a => exact ⟨a,.inr rfl⟩
      | inl s =>
        have hr := P.read_root r; have hr' := P.read_root s
        rw [← hs,read_src] at hr; rw [← hd,read_dst] at hr'
        exact False.elim (L.independent hr hr' (.inl (P.namedEdge_mem i)))

def numberedSide (P : Form) : P.Numbers → Bool := P.side ∘ P.read

end Form

/-- Every power edge comes from an actual template edge in an actual row. -/
lemma ordinary_power_adj_cases {r a e t : ℕ} {T : Pattern r a e} {u v}
    (ha : (T.power t).Adj u v) : ∃ (j : Fin t) (i : Fin e),
    (place j (T.src i) = u ∧ place j (T.dst i) = v) ∨
    (place j (T.src i) = v ∧ place j (T.dst i) = u) := by
  obtain ⟨⟨⟨j,i⟩,he⟩,_⟩ := (fromEdgeSet_adj _).mp ha
  exact ⟨j,i,Sym2.eq_iff.mp he⟩

namespace Form
variable {P : Form} (L : P.Listed)

theorem numbered_proper (t : ℕ) : Proper ((numbered L).power t) (paint P.numberedSide) := by
  intro u v ha
  have hcol i : P.numberedSide ((numbered L).src i) ≠ P.numberedSide ((numbered L).dst i) := by
    simpa only [numberedSide,Function.comp_apply,numbered,read_src,read_dst] using
      (L.valid.2 _ (P.namedEdge_mem i)).2.2
  obtain ⟨j,i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ordinary_power_adj_cases ha
  · simpa only [paint_place] using hcol i
  · simpa only [paint_place] using (hcol i).symm

lemma numbered_adj {t : ℕ} (j : Fin t) {x y : ℕ} (hx : x ∈ P.verts) (hy : y ∈ P.verts)
    (he : P.Join x y) : ((numbered L).power t).Adj (place j (P.number x hx)) (place j (P.number y hy)) := by
  have step {v w : ℕ} (hv : v ∈ P.verts) (hw : w ∈ P.verts) (e : (v,w)∈P.edges) :
      ((numbered L).power t).Adj (place j (P.number v hv)) (place j (P.number w hw)) := by
    simpa only [numbered,src,dst,namedEdge,Equiv.symm_apply_apply] using
      (numbered L).power_adj j (P.edges.equivFin ⟨(v,w),e⟩)
  exact he.elim (step hx hy) (fun e ↦ (step hy hx e).symm)

/-- The cut formulation of connectedness is induction along labelled edges. -/
lemma Conn.propagate {P : Form} (hc : P.Conn) {x₀ : ℕ} (hx₀ : x₀ ∈ P.verts)
    {Q : ℕ → Prop} (h₀ : Q x₀)
    (step : ∀ x ∈ P.verts, ∀ y ∈ P.verts, P.Join x y → Q x → Q y) : ∀ x ∈ P.verts, Q x := by
  classical
  by_contra! hbad
  obtain ⟨x,hx,y,hy,e⟩ := hc (P.verts.filter Q) (filter_ssubset.mpr hbad) ⟨x₀,mem_filter.mpr ⟨hx₀,h₀⟩⟩
  obtain ⟨hyv,hyn⟩ := mem_sdiff.mp hy
  exact hyn (mem_filter.mpr ⟨hyv,step x (mem_filter.mp hx).1 y hyv e (mem_filter.mp hx).2⟩)

/-- Within each row the cut condition connects everything to one numbered
root. That very same root vertex belongs to every row. -/
theorem numbered_preconnected (hc : P.Conn) (hr : P.roots.Nonempty) {t : ℕ} (ht : 0<t) :
    ((numbered L).power t).Preconnected := by
  let r : Fin P.roots.card := ⟨0,card_pos.mpr hr⟩
  let R (u) := ((numbered L).power t).Reachable (.inl r) u
  have row (j : Fin t) (v : P.Numbers) : R (place j v) := by
    let Q (x : ℕ) := ∃ hx : x∈P.verts, R (place j (P.number x hx))
    have h₀ : Q (P.read (.inl r)) := ⟨read_mem L.valid _,by rw [number_read]; exact .rfl⟩
    have allQ := hc.propagate (read_mem L.valid _) h₀ (by
      intro x hx y hy he hh; obtain ⟨_,ha⟩ := hh
      exact ⟨hy,ha.trans ((numbered_adj L j hx hy he).reachable)⟩)
    obtain ⟨_,ha⟩ := allQ _ (read_mem L.valid v)
    simpa only [number_read] using ha
  have allv (v) : R v := by
    rcases v with s | ⟨j,a⟩
    · exact row ⟨0,ht⟩ (.inl s)
    · exact row j (.inr a)
  exact fun u v ↦ (allv u).symm.trans (allv v)

end Form
end
end SC
