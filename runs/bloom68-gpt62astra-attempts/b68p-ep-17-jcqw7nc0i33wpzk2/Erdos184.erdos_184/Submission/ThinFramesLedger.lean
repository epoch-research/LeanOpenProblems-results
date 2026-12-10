import Submission.Region

/-! # Additive accounting for the thin-edge frames

In a partial framing the end budget is the incidence count of its own edge
multiset, not the maximum degree. This budget adds across colors and classes.
-/

namespace EG184.ThinFrames

/-- Express a crossing with a specified first side (the real edge is unordered). -/
def Crosses (U V : Finset ℕ) (e : Edge) : Prop := ∃ x ∈ U, ∃ y ∈ V, e = ed x y

def Meets (a b : Edge) : Prop := ∃ w, w ∈ a ∧ w ∈ b

def Matching (S : Finset Edge) : Prop := (S : Set Edge).Pairwise fun a b => ¬ Meets a b

theorem Matching.mono {S T : Finset Edge} (h : Matching S) (ht : T ⊆ S) : Matching T :=
  fun _ ha _ hb => h (ht ha) (ht hb)

/-- Counts an edge occurrence once if it contains `w`. -/
def incidence (w : ℕ) : Multiset Edge →+ ℕ :=
  Multiset.countPAddMonoidHom (fun e : Edge => w ∈ e)

theorem incidence_singleton (w : ℕ) (e : Edge) :
    incidence w {e} = if w ∈ e then 1 else 0 := by
  change Multiset.countP (fun e : Edge => w ∈ e) (e ::ₘ 0) = _
  rw [Multiset.countP_cons, Multiset.countP_zero, zero_add]

theorem incidence_val (w : ℕ) (S : Finset Edge) :
    incidence w S.val = (S.filter fun e => w ∈ e).card := Multiset.countP_eq_card_filter ..

/-- A partial framing which charges its loads to its own edges. -/
def Framed (g : Region) (E : Multiset Edge) (k : ℕ) : Prop :=
  ∃ B : Framing E, B.price ≤ k ∧ (∀ f ∈ B.fs, LocalFrame g f) ∧
    ∀ w, B.load w ≤ incidence w E

namespace Framed
variable {g : Region} {E F : Multiset Edge} {k k' : ℕ}

theorem mono (h : Framed g E k) (hk : k ≤ k') : Framed g E k' := by
  obtain ⟨B, hp, hB⟩ := h; exact ⟨B, hp.trans hk, hB⟩

theorem paid (h : Cost E k) : Framed g E k :=
  ⟨Framing.ofCost h, (Framing.price_ofCost h).le, (Framing.ok_ofCost h g).local_ok,
    fun _ => Nat.zero_le _⟩

theorem one (f : Frame) (hl : LocalFrame g f) (he : f.fixedEdges = E)
    (hq : ∀ w, f.load w ≤ incidence w E) : Framed g E 1 := by
  let B : Framing E := ⟨[f], 0, 0, cost_nil, by simpa using he⟩
  exact ⟨B, by rfl, by simpa [B] using hl, by simpa [B, Framing.load] using hq⟩

theorem add (h : Framed g E k) (h' : Framed g F k') : Framed g (E+F) (k+k') := by
  obtain ⟨P, hp, hl, hq⟩ := h
  obtain ⟨Q, hp', hl', hq'⟩ := h'
  refine ⟨P.add Q, (Framing.price_add P Q).le.trans (Nat.add_le_add hp hp'), ?_, ?_⟩
  · intro f hf; exact (List.mem_append.mp hf).elim (hl f) (hl' f)
  · intro w; rw [Framing.load_add, map_add]; exact Nat.add_le_add (hq w) (hq' w)

theorem sum {ι : Type*} (I : Finset ι) (edges : ι → Multiset Edge) (price : ι → ℕ)
    (h : ∀ i ∈ I, Framed g (edges i) (price i)) :
    Framed g (∑ i ∈ I, edges i) (∑ i ∈ I, price i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (paid cost_nil : Framed g 0 0)
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Disjoint fibers give exact accounting for *multisets*, hence also for incidence. -/
theorem fiberwise {ι : Type*} [DecidableEq ι] (S : Finset Edge) (I : Finset ι)
    (tag : Edge → ι) (hm : ∀ e ∈ S, tag e ∈ I) (price : ι → ℕ)
    (h : ∀ i ∈ I, Framed g (S.filter fun e => tag e = i).val (price i)) :
    Framed g S.val (∑ i ∈ I, price i) := by
  have H := sum I (fun i => (S.filter fun e => tag e = i).val) price h
  simpa only [← Finset.sum_multiset_singleton, Finset.sum_fiberwise_of_maps_to hm] using H

end Framed

/-- Division only *after* the summation of the individual cardinalities. -/
theorem div_sum_fibers {ι : Type*} [DecidableEq ι] (S : Finset Edge) (I : Finset ι)
    (tag : Edge → ι) (hm : ∀ e ∈ S, tag e ∈ I) {d : ℕ} (hd : 0 < d) :
    (∑ i ∈ I, (S.filter fun e => tag e = i).card / d) ≤ S.card / d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Finset.sum_mul, Finset.card_eq_sum_card_fiberwise hm]
  exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self ..

end EG184.ThinFrames
