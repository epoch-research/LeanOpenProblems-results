import Submission.HeavyTail
/-! Producing protected pairs of the requested parity and finding a rectangle. -/
namespace TurEx.Hvy
open Finset SimpleGraph
open scoped Classical
variable {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]

omit [Fintype W] [DecidableRel G.Adj] in
private theorem extend_protected {k m : ℕ} {x b : W} (hxb : x ≠ b) (Q : Finset W)
    (hQ : m+2 ≤ Q.card) (ha : ∀ y ∈ Q, G.Adj b y)
    (hP : ∀ y ∈ Q, Protected G k (m+1) x y) : Protected G (k+1) m x b := by
  classical
  intro Z hZ hx hb
  have hI := card_insert_le b Z
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card (by omega : (insert b Z).card < Q.card)
  obtain ⟨p,hp,he,hc⟩ := hP y hy (insert b Z) (by omega) (by simp [hxb,hx]) hy'
  have ⟨hs,ht⟩ : beg p = x ∧ tip p = y := Prod.mk.inj he
  have hpZ : clean p Z := fun i hh ↦ hc i (mem_insert_of_mem hh)
  have hpb : ∀ i, p i ≠ b := fun i hh ↦ hc i (by simp [hh])
  refine ⟨Fin.snoc p b,push hp (ht.symm ▸ (ha _ hy).symm) hpb,?_,push_clean hpZ hb⟩
  rw [push_ends,hs]

/-- One-edge tails keep the parity; two-edge tails supply many private choices
for one extra edge, changing the parity. -/
theorem candidates {n k q m d K c T R : ℕ} {S F : Finset (Word W (n+2))}
    (hpar : n+2+2*q = k ∨ n+2+2*q+1 = k) (hR : 2*c*K*(m+2) < R)
    (deg : Degrees G d K) {x₀ z : W} (Y : Finset W) (ok : ∀ p ∈ F, p.ok G)
    (hw : ∀ p ∈ F, beg p = x₀ ∧ tip p ∈ Y ∧ clean p {z})
    (hbig : (T+R)*(K*d)^(n+1) < F.card)
    (hy : ∀ y ∈ Y, d ≤ c*((G.neighborFinset z).filter fun x ↦ supported S x y).card)
    (hpad : ∀ x y, supported S x y → Protected G (n+2+2*q) (m+1) x y) :
    ∃ w : W, w ≠ z ∧ ∃ V : Finset W, T ≤ V.card ∧ ∀ b ∈ V, G.Adj w b ∧
      d ≤ (2*c)*((G.neighborFinset z).filter (fun x ↦ x ≠ b → Protected G k m x b)).card := by
  classical
  let X := G.neighborFinset z
  rcases hpar with rfl | rfl
  · obtain ⟨w,hwz,V,hV,hT,hw⟩ := tail_one (fun v ↦ (deg v).2) ok hw
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right T R)) hbig)
    refine ⟨w,hwz,V,hT,fun b hb ↦ ⟨hw b hb,?_⟩⟩
    refine (hy b (hV hb)).trans (Nat.mul_le_mul (by omega) (card_le_card ?_))
    intro x hx
    obtain ⟨hx,hs⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,fun _ Z hz ↦ hpad x b hs Z (by omega)⟩
  · obtain ⟨w,hwz,V,hT,hb⟩ := tail_two (fun v ↦ (deg v).2) ok hw hbig
    refine ⟨w,hwz,V,hT,?_⟩
    intro b hbV
    obtain ⟨hwb,Q,hQ,hR',hby⟩ := hb b hbV
    have hh := transpose X Q (supported S) (c := c) (r := m+2) ((G.card_neighborFinset_eq_degree z).le.trans (deg z).2)
      (by omega) (by omega) (fun y h ↦ by
        convert! hy y (hQ h) using 3; ext; simp [X])
    refine ⟨hwb,hh.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
    intro x hx
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,fun hxb ↦ extend_protected hxb _ hm ?_ ?_⟩
    · intro y h; simp only [mem_filter] at h; exact hby y h.1
    · intro y h; simp only [mem_filter] at h; exact hpad x y h.2

/-- A bounded set of columns of linear degree contains a large rectangle with
sufficiently many rows. Pigeonhole on the exact subset of neighbors. -/
theorem rectangle {α β : Type} (X : Finset α) (V : Finset β) (rel : α → β → Prop)
    {d K C r T : ℕ} (hV : T ≤ V.card) (hT : 2*C*K*r ≤ T) (hT₀ : 0 < T)
    (hX : X.card ≤ K*d) (hbig : 2*C*(2^T*r) < d)
    (hcol : ∀ b ∈ V, d ≤ C*(X.filter (fun x ↦ rel x b)).card) :
    ∃ U ⊆ X, r ≤ U.card ∧ ∃ Y ⊆ V, r ≤ Y.card ∧ ∀ x ∈ U, ∀ y ∈ Y, rel x y := by
  classical
  obtain ⟨B,hB,hBT⟩ := exists_subset_card_eq hV
  let f (x : α) := B.filter (rel x)
  let good := X.filter (fun x ↦ r ≤ (f x).card)
  have hd : d ≤ 2*C*good.card := transpose X B rel hX (by omega) (by omega) (fun b hb ↦ hcol b (hB hb))
  obtain ⟨Y,hY,hh⟩ := maxFib f (S := good) (T := B.powerset) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    (fun _ _ ↦ mem_powerset.mpr (filter_subset ..))
  rw [card_powerset,hBT] at hh
  let U := fib good f Y
  have hU : r < U.card := by
    by_contra! hc; have hle := Nat.mul_le_mul_left (2^T) hc
    change good.card ≤ 2^T*U.card at hh
    have hh' := Nat.mul_le_mul_left (2*C) (hh.trans hle); omega
  have hycard : r ≤ Y.card := by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
    obtain ⟨hx,h⟩ := mem_fib.mp hx; rw [← h]; exact (mem_filter.mp hx).2
  refine ⟨U,fun x hx ↦ (mem_filter.mp (mem_fib.mp hx).1).1,hU.le,Y,(mem_powerset.mp hY).trans hB,hycard,?_⟩
  intro x hx y hy
  obtain ⟨_,h⟩ := mem_fib.mp hx; rw [← h] at hy; exact (mem_filter.mp hy).2

end TurEx.Hvy
