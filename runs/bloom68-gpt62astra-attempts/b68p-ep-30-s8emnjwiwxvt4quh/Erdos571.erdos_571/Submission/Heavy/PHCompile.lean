import Submission.Heavy.PHRoute
import Submission.Heavy.PHExecute

namespace PP.PH
open Finset
noncomputable section
open Classical

structure Hub (T : Page) (i : ℕ) where
  job : Job
  valid : job.Valid
  canGo : job.B ∨ 3 ≤ T.k
  named : name T.lo job.M = .hub i
  leaf : name T.lo job.R = .direct i
  port : Edge job.M job.R

private def next {T : Page} (hk : 2 ≤ T.k) {i : ℕ} (u : Hub T i) :
    (v : Hub T (i+1)) × Way T.lo u.job.M ((Link.spine i).atPos T.k) T.k v.job.M := by
  let a := (Link.spine i).atPos T.k
  have H := route T.lo u.job u.valid a T.k hk u.canGo (some (.direct (i+1)))
  let q := H.choose
  let w := H.choose_spec.1.some
  have e : Ends T.lo T.k (some (.direct (i+1))) q := H.choose_spec.2
  have eq : q.1.M = q := Prod.ext rfl e.1.symm
  have hq : name T.lo q = .hub (i+1) := by
    have h := w.named T.k (by omega) le_rfl; rw [w.last] at h
    change name T.lo q = a T.k at h
    simpa only [a,Link.atPos,if_neg (show T.k ≠ 0 by omega),if_true,Link.stop] using h
  let v : Hub T (i+1) := ⟨q.1,e.2.2.1.valid.1, by
    by_cases h : T.k = 2
    · exact Or.inl (e.2.2.2 h)
    · exact Or.inr (by omega),eq ▸ hq,e.2.1,eq ▸ e.2.2.1⟩
  exact ⟨v,eq.symm ▸ w⟩

private def hubs (T : Page) (hk : 2 ≤ T.k) : (n : ℕ) → Hub T (T.lo+n)
  | 0 => ⟨.seed,trivial,Or.inl trivial,rfl,rfl,⟨.seed,trivial,by simp [arcs]⟩⟩
  | n+1 => (next hk (hubs T hk n)).1

private def arm {T : Page} (hk : 2 ≤ T.k) {i : ℕ} (u : Hub T i) (j : ℕ) :
    (q : {q : Node // q.2 = .leaf}) × Way T.lo u.job.M ((Link.arm i j).atPos T.k) T.k q.val := by
  have H := route T.lo u.job u.valid ((Link.arm i j).atPos T.k) T.k hk u.canGo none
  exact ⟨⟨H.choose,H.choose_spec.2⟩,H.choose_spec.1.some⟩

private def trace (T : Page) (hk : 2 ≤ T.k) : Link → ℕ → Node
  | .spine i => (next hk (hubs T hk (i-T.lo))).2.path
  | .arm i j => (arm hk (hubs T hk (i-T.lo)) j).2.path

private def label (T : Page) (hk : 2 ≤ T.k) : Pos → Node
  | .hub i => (hubs T hk (i-T.lo)).job.M
  | .direct i => (hubs T hk (i-T.lo)).job.R
  | .mid l s => trace T hk l s
  | .tip i j => trace T hk (.arm i j) T.k

private lemma facts (T : Page) (hk : 2 ≤ T.k) {l : Link} (hl : l ∈ T.links) :
    let w := trace T hk l
    w 0 = label T hk l.start ∧ w T.k = label T hk l.stop ∧
    (∀ s < T.k, Edge (w s) (w (s+1))) ∧
    (∀ s, 0 < s → s ≤ T.k → name T.lo (w s) = l.atPos T.k s) ∧
    (∀ s, 0 < s → s < T.k → (w s).2 ≠ .leaf) := by
  cases l with
  | spine i =>
    have hi : T.lo ≤ i := by simp [Page.links,Page.hubs] at hl; exact hl.1
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
    let w := (next hk (hubs T hk n)).2
    dsimp only [trace,label,Link.start,Link.stop]
    rw [show T.lo+n-T.lo = n by omega, show T.lo+n+1-T.lo = n+1 by omega]
    exact ⟨w.first,w.last,w.edge,w.named,w.inner⟩
  | arm i j =>
    have hi : T.lo ≤ i := by simp [Page.links,Page.hubs] at hl; exact hl.1.1
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
    let w := (arm hk (hubs T hk n) j).2
    dsimp only [trace,label,Link.start,Link.stop]
    rw [show T.lo+n-T.lo = n by omega]
    exact ⟨w.first,rfl,w.edge,w.named,w.inner⟩

private lemma traced (T : Page) (hk : 2 ≤ T.k) {l : Link} (hl : l ∈ T.links) (s) :
    label T hk (l.atPos T.k s) = trace T hk l s := by
  obtain ⟨hf,hl',_⟩ := facts T hk hl
  by_cases hz : s = 0
  · simpa [Link.atPos,hz] using hf.symm
  by_cases he : s = T.k
  · simpa [Link.atPos,hz,he,show T.k ≠ 0 by omega] using hl'.symm
  simp [Link.atPos,hz,he,label]

structure Sketch (T : Page) where
  f : Pos → Node
  tags : ∀ x ∈ T.vertices, name T.lo (f x) = x ∧ ((f x).2 = .leaf ↔ x.Root) ∧ (f x).1.Valid
  adj : ∀ e ∈ T.edges, Edge (f e.1) (f e.2)

/-- Compile all spine and terminal links; direct roots are instruction leaves at the arrival hubs. -/
def compile (T : Page) (hk : 2 ≤ T.k) : Sketch T where
  f := label T hk
  tags := by
    intro x hx
    have H (i) (h : i ∈ T.hubs) : T.lo + (i-T.lo) = i := Nat.add_sub_of_le (mem_Ico.mp h).1
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        let u := hubs T hk (i-T.lo)
        exact ⟨u.leaf.trans (congrArg Pos.direct (H i hi)),by simp [label],u.valid⟩
      · obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        have hl : Link.arm i j ∈ T.links := mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hj⟩)
        have h := (facts T hk hl).2.2.2.1 T.k (by omega) le_rfl
        let w := (arm hk (hubs T hk (i-T.lo)) j)
        have he : (trace T hk (.arm i j) T.k).2 = .leaf := by change (w.2.path T.k).2 = _; rw [w.2.last]; exact w.1.prop
        have hv := ((facts T hk hl).2.2.1 (T.k-1) (by omega)).valid.2
        exact ⟨by simpa [label,Link.atPos,show T.k ≠ 0 by omega] using h, by simpa [label] using he,
          by simpa [label,show T.k - 1 + 1 = T.k by omega] using hv⟩
    · rcases mem_union.mp h with h|h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        let u := hubs T hk (i-T.lo)
        exact ⟨u.named.trans (congrArg Pos.hub (H i hi)),by simp [label],u.valid⟩
      · obtain ⟨l,hl,h⟩ := mem_biUnion.mp h
        obtain ⟨s,hs,rfl⟩ := mem_image.mp h
        obtain ⟨h1,h2⟩ := mem_Ico.mp hs
        obtain ⟨_,_,he,hn,hr⟩ := facts T hk hl
        exact ⟨by simpa [label,Link.atPos,show s ≠ 0 by omega,show s ≠ T.k by omega] using hn s h1 h2.le,
          by simpa [label] using hr s h1 h2, (he s h2).valid.1⟩
  adj := by
    intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨i,_,rfl⟩ := mem_image.mp he; exact (hubs T hk (i-T.lo)).port
    · obtain ⟨l,hl,he⟩ := mem_biUnion.mp he
      obtain ⟨s,hs,rfl⟩ := mem_image.mp he
      dsimp only; rw [traced T hk hl,traced T hk hl]
      exact (facts T hk hl).2.2.1 s (mem_range.mp hs)

/-- Compile a fixed schedule before any of the host-dependent choices are made. -/
theorem program (T : Page) (hk : 2 ≤ T.k) : ∃ l, Ordered l ∧
    ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {r N t : ℕ}, Arena G r N →
    1 ≤ r → 0 < t → need r l t ≤ N → Packed T t G := by
  let S := compile T hk
  let J (e : Pos × Pos) := if h : e ∈ T.edges then (S.adj _ h).choose else .seed
  have hj {e} (h : e ∈ T.edges) : (J e).Valid ∧ (S.f e.1,S.f e.2) ∈ arcs (J e) := by
    simpa [J,h] using (S.adj _ h).choose_spec
  let K := T.vertices.image (fun x => (S.f x).1) ∪ T.edges.image J
  obtain ⟨l,ho,hl⟩ := schedule K (by
    intro j h; rcases mem_union.mp h with h|h <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    · exact (S.tags x hx).2.2
    · exact (hj hx).1)
  refine ⟨l,ho,?_⟩
  intro V _ G r N t A hr ht cap
  obtain ⟨f,ha,hf⟩ := realize A ho hr ht cap
  have hL {x} (h : x ∈ T.vertices) := hl _ (mem_union_left _ (mem_image_of_mem _ h))
  refine ⟨fun i x => f i (S.f x),fun i e he => ha (J e) (hl _ (mem_union_right _ (mem_image_of_mem _ he))) _ (hj he).2 i,?_⟩
  intro i j x hx y hy
  rw [hf _ (hL hx) _ (hL hy), (S.tags _ hx).2.1]
  exact and_congr_left' ⟨fun h => (S.tags _ hx).1.symm.trans ((congrArg (name T.lo) h).trans (S.tags _ hy).1),congrArg S.f⟩

end
end PP.PH
