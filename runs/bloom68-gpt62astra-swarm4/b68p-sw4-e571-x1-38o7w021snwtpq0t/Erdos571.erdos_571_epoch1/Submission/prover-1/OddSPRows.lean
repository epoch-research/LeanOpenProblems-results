import Submission.ShortPath
import Submission.OddKernel
import Submission.OddBush

/-!
# From clean oriented simple paths to the odd kernel

A witness runs from `a` through `w` to its tip `y`. The prefix length is
`i = s.extra + 1` and the tail length is `h`, so `j = i + h`. Split one
has pivot `w`; split two has pivot the vertex immediately *after* `w`.
`rows` uses an embedding, not a projection to endpoint pairs.

`ProperCap` is a hypothesis only about shorter ordered subpaths of the
supplied witnesses. Richness of the endpoints themselves is tested in `G`,
not in the family of cleaned witnesses. The obstruction bound counts paths
starting at `w`, not all full witnesses through an obstructing vertex.
-/

namespace Erdos571.OddSPRows
open Finset OddKernel
open OddBush (StemPath)
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {s : Split} {j h A : ℕ}

/-- The vertex at (natural) position `k` of an ordered simple path. -/
def atPos (p : SP.Path G j) (k : ℕ) (hk : k ≤ j) : V := p.val ⟨k, by omega⟩

/-- The hub of a witness: its second vertex, not its start. -/
def hub (p : SP.Path G j) (hj : 0 < j) : V := atPos p 1 hj

/-- Only the stem orientation of *members of `C`* is needed. -/
def Oriented (C : Finset (SP.Path G j)) (shore : Finset V) (hj : 0 < j) : Prop :=
  ∀ p ∈ C, hub p hj ∉ shore ∧ p.start ∈ shore

/-- The actual ordered `h`-path in positions `s.extra+1,...,j`. -/
def tailPath (len : j = s.extra+1+h) (p : SP.Path G j) : SP.Path G h :=
  StemPath.segment p (s.extra+1) h (by omega)

/-- The stem is stored in kernel order `(w,a)`; the suffix is stored in forward order. -/
def encode (len : j = s.extra+1+h) (p : SP.Path G j) : Label V h :=
  ((hub p (by omega), p.start), (tailPath len p).val)

theorem tailPath_apply (len : j = s.extra+1+h) (p : SP.Path G j) (k : Fin (h+1)) :
    (tailPath len p).val k = atPos p (s.extra+1+k.val) (by have := k.isLt; omega) := rfl

@[simp] theorem tailPath_finish (len : j = s.extra+1+h) (p : SP.Path G j) :
    (tailPath len p).finish = p.finish := by
  apply congrArg p.val
  exact Fin.ext len.symm

private theorem extra_le_one (s : Split) : s.extra ≤ 1 := by cases s <;> decide

/-- No multiplicity is lost by keeping just the stem and the *entire* tail.
The only coordinates not covered by the tail can be 0 and 1. -/
theorem encode_injective (len : j = s.extra+1+h) :
    Function.Injective (encode (G := G) len) := by
  intro p q eq
  apply StemPath.ext; intro k
  by_cases h₀ : k.val = 0
  · have e : k = 0 := Fin.ext h₀
    rw [e]; exact congrArg (fun t : Label V h ↦ t.1.2) eq
  by_cases h₁ : k.val = 1
  · have e : k = ⟨1, by omega⟩ := Fin.ext h₁
    rw [e]; exact congrArg (fun t : Label V h ↦ t.1.1) eq
  have := extra_le_one s
  let b : Fin (h+1) := ⟨k.val-(s.extra+1), by have := k.isLt; omega⟩
  have eb := congrArg (fun t : Label V h ↦ t.2 b) eq
  have e : (⟨s.extra+1+b.val, by have := b.isLt; omega⟩ : Fin (j+1)) = k := by
    apply Fin.ext; change s.extra+1+(k.val-(s.extra+1)) = k.val; omega
  change p.val ⟨s.extra+1+b.val, _⟩ = q.val ⟨s.extra+1+b.val, _⟩ at eb
  rwa [e] at eb

private theorem encode_at (len : j = s.extra+1+h) (p : SP.Path G j) :
    s.At G (encode len p).1.1 (pivot (encode len p).2) := by
  cases s with
  | one => rfl
  | two => exact p.property ⟨1, by simp [Split.extra] at len; omega⟩

private theorem encode_off_rep (len : j = s.extra+1+h) (p : SP.Path G j) (k : Fin (h+1)) :
    (encode len p).2 k ≠ (encode len p).1.2 := by
  intro eq
  have e := congrArg Fin.val (p.val.injective eq)
  change s.extra+1+k.val = 0 at e; omega

private theorem encode_off_hub (len : j = s.extra+1+h) (p : SP.Path G j) (k : Fin (h+1))
    (afterHub : s = .two ∨ k.val ≠ 0) : (encode len p).2 k ≠ (encode len p).1.1 := by
  intro eq
  have e := congrArg Fin.val (p.val.injective eq)
  change s.extra+1+k.val = 1 at e
  rcases afterHub with rfl | hk
  · simp [Split.extra] at e; omega
  · omega

/-- The canonical row table of the supplied oriented rich witnesses. No counting
or multiplicity hypotheses (and no finiteness of the host) are needed to form it. -/
def rows (len : j = s.extra+1+h) (C : Finset (SP.Path G j)) (shore : Finset V)
    (orient : Oriented C shore (by omega)) (red : ∀ p ∈ C, SP.Rich G j A p.start p.finish) :
    Rows G s h (SP.Rich G j A) where
  shore := shore
  paths := C.map ⟨encode len, encode_injective len⟩
  oriented := by intro t ht; obtain ⟨p, hp, rfl⟩ := mem_map.mp ht; exact orient p hp
  stem_adj := by intro t ht; obtain ⟨p, _, rfl⟩ := mem_map.mp ht; exact (p.property ⟨0, by omega⟩).symm
  split_at := by intro t ht; obtain ⟨p, _, rfl⟩ := mem_map.mp ht; exact encode_at len p
  tail_adj := by intro t ht; obtain ⟨p, _, rfl⟩ := mem_map.mp ht; exact (tailPath len p).property
  tail_inj := by intro t ht; obtain ⟨p, _, rfl⟩ := mem_map.mp ht; exact (tailPath len p).val.injective
  off_rep := by intro t ht; obtain ⟨p, _, rfl⟩ := mem_map.mp ht; exact encode_off_rep len p
  off_hub := by intro t ht; obtain ⟨p, _, rfl⟩ := mem_map.mp ht; exact encode_off_hub len p
  red := by
    intro t ht; obtain ⟨p, hp, rfl⟩ := mem_map.mp ht
    change SP.Rich G j A p.start (tailPath len p).finish
    rw [tailPath_finish]; exact red p hp

/-- `q` is an *ordered contiguous* subpath of a member of `C`, not just a
path with vertices or endpoints in common. -/
def Occurs {ℓ : ℕ} (C : Finset (SP.Path G j)) (q : SP.Path G ℓ) : Prop :=
  ∃ p ∈ C, ∃ (o : ℕ) (fit : o+ℓ ≤ j), StemPath.segment p o ℓ fit = q

/-- A cap on proper subpath cohorts. In particular it says nothing about
length `j`, the multiplicity of full witnesses through a hub, or row counts. -/
def ProperCap (C : Finset (SP.Path G j)) (M : ℕ → ℕ) : Prop :=
  ∀ ℓ < j, ∀ (x y : V) (Q : Finset (SP.Path G ℓ)),
    (∀ q ∈ Q, Occurs C q ∧ q.start = x ∧ q.finish = y) → #Q ≤ M ℓ

/-- Obtain the allowed cap from light proper segments and the count of actual
light paths with given ends. With PathBounds, `StemPath.segment` agrees with
`SP.Path.subpath` by `rfl`: use `SP.light_subpath_of_no_rich_proper` on each
clean witness and `fun ℓ _ x y ↦ SP.natCard_lightPaths_le T ℓ x y`. The
shorter-length cutoff `T` need not have anything to do with the final `A`. -/
theorem properCap_of_light [Finite V] {C : Finset (SP.Path G j)} {T M : ℕ → ℕ}
    (clean : ∀ p ∈ C, ∀ o ℓ (fit : o+ℓ ≤ j), ℓ < j → SP.Light G T (StemPath.segment p o ℓ fit))
    (bounded : ∀ ℓ < j, ∀ x y, Nat.card {q : SP.Path G ℓ // q.start = x ∧ q.finish = y ∧ SP.Light G T q} ≤ M ℓ) :
    ProperCap C M := by
  intro ℓ hℓ x y Q hQ
  let f (t : Q) : {q : SP.Path G ℓ // q.start = x ∧ q.finish = y ∧ SP.Light G T q} :=
    ⟨t.val, by
      obtain ⟨⟨p, hp, o, fit, he⟩, hx, hy⟩ := hQ _ t.property
      exact ⟨hx, hy, he ▸ clean p hp o ℓ fit hℓ⟩⟩
  have inj : Function.Injective f := fun _ _ e ↦ Subtype.ext (Subtype.mk.inj e)
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := ↥Q), Fintype.card_coe] at le
  exact le.trans (bounded ℓ hℓ x y)

/-- Degree-only coefficient for one forbidden vertex in a continuation from `w`. -/
def hitCoeff (s : Split) (h K : ℕ) := (s.extra+h) * K^(s.extra+h-1)

open scoped Classical in
/-- For a retained tip there is a *single* safe path `q` that works for all
chosen representatives. Completing each stem to this `q` gives an actual
member of `C`, with the indicated start, hub and finish. -/
def CommonPath (len : j = s.extra+1+h) (C : Finset (SP.Path G j)) (w : V)
    (W S : Finset V) (v y : V) : Prop :=
  ∃ q : SP.Path G h, q.start = v ∧ q.finish = y ∧ Disjoint (foot w q.val) (W ∪ S) ∧
    ∀ a ∈ S, ∃ p ∈ C, p.start = a ∧ hub p (by omega) = w ∧ p.finish = y ∧ tailPath len p = q

section Table
variable (len : j = s.extra+1+h) (C : Finset (SP.Path G j)) (shore : Finset V)
    (orient : Oriented C shore (by omega)) (red : ∀ p ∈ C, SP.Rich G j A p.start p.finish)
local notation "I" => rows len C shore orient red

@[simp] theorem rows_shore : (I).shore = shore := rfl

@[simp] theorem card_rows_paths : #(I).paths = #C := card_map _

theorem mem_rows_paths {t : Label V h} : t ∈ (I).paths ↔ ∃ p ∈ C, encode len p = t := mem_map

private theorem prefix_source {v : V} {e : Stem V} (he : e ∈ (I).prefixes v) :
    ∃ p ∈ C, (tailPath len p).start = v ∧ (encode len p).1 = e := by
  classical
  obtain ⟨t, ht, rfl⟩ := mem_image.mp he
  obtain ⟨ht, hv⟩ := mem_filter.mp ht
  obtain ⟨p, hp, rfl⟩ := (mem_rows_paths len C shore orient red).mp ht
  exact ⟨p, hp, hv, rfl⟩

private theorem tail_source {v : V} {r : Tail V h} (hr : r ∈ (I).tailsAt v) :
    ∃ p ∈ C, (tailPath len p).start = v ∧ (encode len p).2 = r := by
  classical
  obtain ⟨ht, hv⟩ := mem_filter.mp hr
  obtain ⟨t, htrow, rfl⟩ := mem_image.mp ht
  obtain ⟨p, hp, rfl⟩ := (mem_rows_paths len C shore orient red).mp htrow
  exact ⟨p, hp, hv, rfl⟩

private theorem prefix_end (p : SP.Path G j) :
    (StemPath.take p (s.extra+1) (by omega)).tip = (tailPath len p).start := by
  apply congrArg p.val; apply Fin.ext; change 0+(s.extra+1) = s.extra+1+0; omega

open scoped Classical in
/-- The short side counts ordered `a`-to-pivot prefixes, *not* paths from
`v` with their orientation reversed. Only here is `h > 0` needed for properness. -/
theorem prefix_mult {M : ℕ → ℕ} (hh : 0 < h) (cap : ProperCap C M) (v a : V) :
    #(((I).prefixes v).filter fun e ↦ e.2 = a) ≤ M (s.extra+1) := by
  let pre (p : SP.Path G j) : SP.Path G (s.extra+1) := StemPath.take p (s.extra+1) (by omega)
  let Q := (C.image pre).filter fun q ↦ q.start = a ∧ q.finish = v
  apply le_trans (b := #Q) _ (cap (s.extra+1) (by omega) a v Q ?_)
  · apply card_le_card_of_surjOn (fun q : SP.Path G (s.extra+1) ↦ (hub q (by omega), q.start))
    intro e he
    obtain ⟨he, ha⟩ := mem_filter.mp he
    obtain ⟨p, hp, hv, rfl⟩ := prefix_source len C shore orient red he
    exact ⟨pre p, mem_filter.mpr ⟨mem_image_of_mem _ hp, ha, (prefix_end len p).trans hv⟩, rfl⟩
  · intro q hq
    obtain ⟨ht, hx, hy⟩ := mem_filter.mp hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    exact ⟨⟨p, hp, 0, by omega, rfl⟩, hx, hy⟩

open scoped Classical in
/-- All suffixes from one pivot, as full paths, are bounded by the degree estimate. -/
theorem tail_cap [Fintype V] {D : ℕ} (degree : ∀ w, G.degree w ≤ D) (v : V) :
    #((I).tailsAt v) ≤ D^h := by
  let Q := (C.image (tailPath len)).filter fun q ↦ q.start = v
  apply le_trans (b := #Q) _ (StemPath.card_from_le degree Q (fun _ hq ↦ (mem_filter.mp hq).2))
  apply card_le_card_of_surjOn (fun q : SP.Path G h ↦ (q.val : Tail V h))
  intro r hr
  obtain ⟨p, hp, hv, eq⟩ := tail_source len C shore orient red hr
  exact ⟨tailPath len p, mem_filter.mpr ⟨mem_image_of_mem _ hp, hv⟩, eq⟩

open scoped Classical in
/-- Only actual, proper, forward `v`-to-`y` subpaths are charged. -/
theorem tail_mult {M : ℕ → ℕ} (cap : ProperCap C M) (v y : V) :
    #(((I).tailsAt v).filter fun r ↦ tip r = y) ≤ M h := by
  let Q := (C.image (tailPath len)).filter fun q ↦ q.start = v ∧ q.finish = y
  apply le_trans (b := #Q) _ (cap h (by omega) v y Q ?_)
  · apply card_le_card_of_surjOn (fun q : SP.Path G h ↦ (q.val : Tail V h))
    intro r hr
    obtain ⟨hr, hy⟩ := mem_filter.mp hr
    obtain ⟨p, hp, hv, rfl⟩ := tail_source len C shore orient red hr
    exact ⟨tailPath len p, mem_filter.mpr ⟨mem_image_of_mem _ hp, hv, hy⟩, rfl⟩
  · intro q hq
    obtain ⟨ht, hx, hy⟩ := mem_filter.mp hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    exact ⟨⟨p, hp, s.extra+1, by omega, rfl⟩, hx, hy⟩

/-- The label of a continuation of length `s.extra+h` from the hub. -/
private def trim (q : SP.Path G (s.extra+h)) : Tail V h :=
  (StemPath.segment q s.extra h le_rfl).val

private theorem trim_segment (p : SP.Path G j) :
    trim (s := s) (StemPath.segment p 1 (s.extra+h) (by omega)) = (encode len p).2 := by
  funext k
  apply congrArg p.val; apply Fin.ext; change 1+(s.extra+k.val) = s.extra+1+k.val; omega

open scoped Classical in
/-- Cost of one collision off the hub. At split two this includes collisions
*at the pivot*. We charge trimmed labels to actual ordered paths out of `w`,
of length `s.extra+h`, discarding all choice of starting representative `a`. -/
theorem hit [Fintype V] {K d : ℕ} (degree : ∀ w, G.degree w ≤ K*d) (w z : V) (hzw : z ≠ w) :
    #(((I).atHub w).filter fun r ↦ z ∈ foot w r) ≤ hitCoeff s h K * d^(s.extra+h-1) := by
  let cont (p : SP.Path G j) := StemPath.segment p 1 (s.extra+h) (by omega)
  let Q := (C.image cont).filter fun q ↦ q.root = w
  have le : #(((I).atHub w).filter fun r ↦ z ∈ foot w r) ≤ #(Q.filter fun q ↦ z ∈ StemPath.foot q) := by
    apply card_le_card_of_surjOn (trim (s := s))
    intro r hr
    obtain ⟨hr, hz⟩ := mem_filter.mp hr
    obtain ⟨a, ha⟩ := (I).mem_atHub.mp hr
    obtain ⟨p, hp, he⟩ := (mem_rows_paths len C shore orient red).mp ha
    have hw : (cont p).root = w := congrArg (fun t : Label V h ↦ t.1.1) he
    have eq : trim (cont p) = r := (trim_segment len p).trans (congrArg Prod.snd he)
    refine ⟨cont p, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hp, hw⟩, ?_⟩, eq⟩
    obtain ⟨k, _, ek⟩ := mem_image.mp (mem_of_mem_erase hz)
    rw [← eq] at ek
    have hzv : z ∈ StemPath.vertices (cont p) := by
      exact mem_image.mpr ⟨⟨s.extra+k.val, by have := k.isLt; omega⟩, mem_univ _, ek⟩
    exact ((StemPath.mem_vertices_iff _).mp hzv).resolve_left (fun ew ↦ hzw (ew.trans hw))
  calc
    _ ≤ _ := le.trans (StemPath.card_hit_le degree Q (fun _ hq ↦ (mem_filter.mp hq).2) z)
    _ = _ := by rw [mul_pow, ← mul_assoc]; rfl

open scoped Classical in
/-- All five primitive kernel bounds. No positivity of `K,d` or of either
multiplicity cap is assumed. -/
theorem bounds [Fintype V] {K d : ℕ} {M : ℕ → ℕ} (hh : 0 < h)
    (degree : ∀ w, G.degree w ≤ K*d) (cap : ProperCap C M) :
    Bounds (I) K d (M (s.extra+1)) (M h) (hitCoeff s h K) :=
  ⟨degree, prefix_mult len C shore orient red hh cap, tail_cap len C shore orient red degree,
    tail_mult len C shore orient red cap, hit len C shore orient red degree⟩

/-- Decode the simultaneous suffix certificate of a reservoir. This does not
need a positive layer count: the tail itself is always an actual witnessed path. -/
theorem commonPath {w : V} {L W S : Finset V} {v : V} {Y : Finset V} {d m θ η : ℕ}
    (R : Reservoir (I) w L W S v Y d m θ η) {y : V} (hy : y ∈ Y) :
    CommonPath len C w W S v y := by
  obtain ⟨r, hr, hend, safe, all⟩ := R.common_tail y hy
  obtain ⟨p, _, hv, er⟩ := tail_source len C shore orient red hr
  let q := tailPath len p
  have eq : (q.val : Tail V h) = r := er
  have ey : q.finish = y := (congrArg tip eq).trans hend
  refine ⟨q, hv, ey, eq ▸ safe, ?_⟩
  intro a ha
  obtain ⟨u, hu, eu⟩ := (mem_rows_paths len C shore orient red).mp (all a ha)
  have et : tailPath len u = q := StemPath.ext fun k ↦ congrFun ((congrArg Prod.snd eu).trans eq.symm) k
  exact ⟨u, hu, congrArg (fun t : Label V h ↦ t.1.2) eu, congrArg (fun t : Label V h ↦ t.1.1) eu,
    (tailPath_finish len u).symm.trans (et ▸ ey), et⟩

/-- The extra guarantees of the dense graph in `highKernel`. They hold at
*every* sufficiently large oriented star, for any taboo obeying the budget.
In addition to the original `OddKernel.Reservoir`, each tip gives a shared
actual `SP.Path` and full witnesses in `C`, via `CommonPath`. -/
structure HighStars (H : SimpleGraph V) (K d P Mi Mh B : ℕ) : Prop where
  graph_eq : H = graphOf ((I).highStems d (degreeDen P Mi K h) (stemDen P K))
  edge_iff : ∀ w a, H.Adj w a ∧ a ∈ shore ↔
    (w,a) ∈ (I).highStems d (degreeDen P Mi K h) (stemDen P K)
  extract : let γ := stemDen P K
    ∀ m > 0, ∀ (w : V) (L W : Finset V), inputCount s h m K γ ≤ #L →
      (∀ a ∈ L, H.Adj w a ∧ a ∈ shore) → 2*γ*#W*B ≤ d →
      ∃ S v Y, Reservoir (I) w L W S v Y d m (degreeDen P Mi K h) (endpointDen s h m K γ Mh) ∧
        ∀ y ∈ Y, CommonPath len C w W S v y

open scoped Classical in
private theorem kernel_from_bounds [Fintype V] {K d P Mi Mh B : ℕ} (b : Bounds (I) K d Mi Mh B)
    (hP : 0 < P) (hK : 0 < K) (hd : 0 < d) (hi : 0 < Mi) (hh : 0 < h)
    (mass : Fintype.card V * d^j ≤ P * #C) :
    ∃ H : SimpleGraph V, H ≤ G ∧ Fintype.card V * d ≤ edgeDen P K s h * #H.edgeFinset ∧
      HighStars len C shore orient red H K d P Mi Mh B := by
  have mass' : Fintype.card V * d^(s.extra+h+1) ≤ P * #(I).paths := by
    simpa only [show s.extra+h+1 = j by omega, card_rows_paths] using mass
  let E := (I).highStems d (degreeDen P Mi K h) (stemDen P K)
  obtain ⟨hsub, hcard, edges⟩ := (I).graphOf_spec (show E ⊆ (I).stems from filter_subset _ _)
  refine ⟨graphOf E, hsub, hcard ▸ (I).dense_stems b hK hd hi mass', rfl, edges, ?_⟩
  intro γ m hm w L W henough hstar hbudget
  have hγ : 0 < γ := by dsimp [γ, stemDen]; positivity
  obtain ⟨S, v, Y, R⟩ := (I).extract b hK hd hγ hh hm w L W henough
    (fun a ha ↦ (edges w a).mp (hstar a ha)) hbudget
  exact ⟨S, v, Y, R, fun _ hy ↦ commonPath len C shore orient red R hy⟩

open scoped Classical in
/-- **Path-level high kernel.** Input mass counts the actual oriented clean
paths, with exponent `j`. No positivity of `M` or lower bound on richness
amplitude `A` is required. Only the prefix multiplier is rounded up to one
for the kernel's positive degree denominator. For fixed shorter caps `M`,
density, input-count, output and taboo constants are independent of `A`. -/
theorem highKernel [Fintype V] {K d P : ℕ} {M : ℕ → ℕ} (hh : 0 < h)
    (degree : ∀ w, G.degree w ≤ K*d) (cap : ProperCap C M) (hP : 0 < P) (hK : 0 < K) (hd : 0 < d)
    (mass : Fintype.card V * d^j ≤ P * #C) :
    ∃ H : SimpleGraph V, H ≤ G ∧ Fintype.card V * d ≤ edgeDen P K s h * #H.edgeFinset ∧
      HighStars len C shore orient red H K d P (max 1 (M (s.extra+1))) (M h) (hitCoeff s h K) := by
  have b := bounds len C shore orient red hh degree cap
  apply kernel_from_bounds len C shore orient red _ hP hK hd (by omega) hh mass
  exact ⟨b.degree, fun v a ↦ (b.prefix_mult v a).trans (le_max_right ..), b.tail_cap, b.tail_mult, b.hit⟩

end Table

section TwoEdges
variable (C : Finset (SP.Path G 2)) (shore : Finset V) (orient : Oriented C shore (by decide))
    (red : ∀ p ∈ C, SP.Rich G 2 A p.start p.finish)
open scoped Classical in
/-- At `j = 2` the two legs are single edges: no light-path cap is needed. -/
theorem bounds_two_edges [Fintype V] {K d : ℕ} (degree : ∀ w, G.degree w ≤ K*d) :
    Bounds (rows (s := .one) (h := 1) rfl C shore orient red) K d 1 1 1 :=
  Rows.two_edge_bounds _ degree

open scoped Classical in
/-- The two-edge high kernel, from degree and oriented rich path mass alone. -/
theorem highKernel_two_edges [Fintype V] {K d P : ℕ} (degree : ∀ w, G.degree w ≤ K*d)
    (hP : 0 < P) (hK : 0 < K) (hd : 0 < d) (mass : Fintype.card V * d^2 ≤ P * #C) :
    ∃ H : SimpleGraph V, H ≤ G ∧ Fintype.card V * d ≤ edgeDen P K .one 1 * #H.edgeFinset ∧
      HighStars (s := .one) (h := 1) rfl C shore orient red H K d P 1 1 1 :=
  kernel_from_bounds (s := .one) (h := 1) rfl C shore orient red (bounds_two_edges C shore orient red degree)
    hP hK hd (by decide) (by decide) mass

end TwoEdges
end
end Erdos571.OddSPRows
