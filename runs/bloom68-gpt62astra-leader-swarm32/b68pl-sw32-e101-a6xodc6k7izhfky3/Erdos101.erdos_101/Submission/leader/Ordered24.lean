import FormalConjecturesUtil

/-! # Separated pencil sectors in a dense partial four-net -/

namespace Erdos101.OrderedSectors
open Finset

/-- If every pair is in at most one 4-edge and the number of 4-edges has positive
quadratic density, four disjoint *consecutive intervals* of ranks contain a
positive proportion of the edges in the specified order.  This gives four
separated sectors for any injective linear coordinate used for ranking. -/
theorem rankSeparatedOfDense {H : Type*} [Fintype H] {n K : ℕ} (hk : 0 < K)
    (hn : 4*K ≤ n) (q : H → Fin 4 → Fin n) (hq : ∀ e, StrictMono (q e))
    (hpair : ∀ {e e' : H} {i j k l : Fin 4}, i < j → k < l →
      q e i = q e' k → q e j = q e' l → e = e')
    (hd : n^2 ≤ K * Fintype.card H) :
    ∃ (F : Finset H) (J : Fin 4 → Fin (4*K+1)),
      StrictMono J ∧ Fintype.card H ≤ (2 * (4*K+1)^4) * F.card ∧
      (∀ e ∈ F, ∀ i, (q e i).val / (n / (4*K) + 1) = (J i).val) ∧
      (∀ e ∈ F, ∀ e' ∈ F, ∀ i j, i < j → q e i < q e' j) := by
  classical
  let d := 4*K
  let w := n/d+1
  have hdpos : 0 < d := by dsimp [d]; omega
  have hwpos : 0 < w := Nat.succ_pos _
  have hnd : n < d*w := by
    have hmod := Nat.mod_lt n hdpos
    have hsum := Nat.mod_add_div n d
    simp only [w, Nat.mul_add, Nat.mul_one]
    omega
  let bin (a : Fin n) : Fin (d+1) := ⟨a.val / w, by
    have h1 := (Nat.div_lt_iff_lt_mul hwpos).mpr (a.isLt.trans hnd)
    omega⟩
  have hbinMono : Monotone bin := by
    intro a a' haa
    exact Nat.div_le_div_right (show a.val ≤ a'.val from haa)
  let tag (e : H) (i : Fin 4) := bin (q e i)
  let good := univ.filter (fun e => StrictMono (tag e))
  let bad := univ.filter (fun e => ¬ StrictMono (tag e))
  have ht : good.card + bad.card = Fintype.card H := by
    simpa [good,bad] using Finset.card_filter_add_card_filter_not (s := (univ : Finset H)) (fun e => StrictMono (tag e))
  have badPair (e : {e // e ∈ bad}) : ∃ i j, i < j ∧ bin (q e.val i) = bin (q e.val j) := by
    have he : ¬ StrictMono (tag e.val) := (mem_filter.mp e.prop).2
    have hm : Monotone (tag e.val) := hbinMono.comp (hq e.val).monotone
    by_contra h
    apply he
    intro i j hij
    exact lt_of_le_of_ne (hm hij.le) (fun h' => h ⟨i,j,hij,h'⟩)
  choose i j hij heq using badPair
  let key (e : {e // e ∈ bad}) : Fin n × Fin w :=
    (q e.val (i e), ⟨(q e.val (j e)).val % w, Nat.mod_lt _ hwpos⟩)
  have hkinj : Function.Injective key := by
    intro e f h
    have hfst : q e.val (i e) = q f.val (i f) := congrArg Prod.fst h
    have hfmod : (q e.val (j e)).val % w = (q f.val (j f)).val % w := congrArg (fun z : Fin n × Fin w => z.2.val) h
    have hfd : (q e.val (j e)).val / w = (q f.val (j f)).val / w :=
      congrArg Fin.val ((heq e).symm.trans ((congrArg bin hfst).trans (heq f)))
    have hs : q e.val (j e) = q f.val (j f) := Fin.ext <| by
      have h1 := Nat.mod_add_div (q e.val (j e)).val w
      have h2 := Nat.mod_add_div (q f.val (j f)).val w
      rw [hfmod,hfd] at h1
      exact h1.symm.trans h2
    exact Subtype.ext (hpair (hij e) (hij f) hfst hs)
  have hb : bad.card ≤ n*w := by simpa using Fintype.card_le_of_injective key hkinj
  have hkw : 2*K*w ≤ n := by
    have h1 := Nat.mul_div_le n d
    dsimp [w]
    dsimp [d] at h1 ⊢
    nlinarith
  have hh : 2 * bad.card ≤ Fintype.card H := by
    apply (mul_le_mul_iff_right₀ hk).mp
    calc
      K*(2*bad.card) ≤ K*(2*(n*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
      _ = n*(2*K*w) := by ring
      _ ≤ n*n := Nat.mul_le_mul_left _ hkw
      _ ≤ K*Fintype.card H := by simpa [sq] using hd
  have hg : Fintype.card H ≤ 2*good.card := by omega
  have hn0 : 0 < n := by omega
  have hH0 : 0 < Fintype.card H := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hd; omega
  have hg0 : 0 < good.card := by omega
  let B := Fin 4 → Fin (d+1)
  let sig (b : B) := good.filter (fun e => tag e = b)
  have sumsig : ∑ b : B, (sig b).card = good.card := by
    exact (Finset.card_eq_sum_card_fiberwise (s := good) (t := (univ : Finset B))
        (f := tag) (by simp)).symm
  obtain ⟨b, -, hbest⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset B))
    (f := fun _ => good.card) (g := fun b => (d+1)^4 * (sig b).card) univ_nonempty (by
      rw [← Finset.mul_sum,sumsig]
      simp [B])
  have hspos : 0 < (sig b).card := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.mul_zero] at hbest
    exact Nat.not_lt_of_ge hbest hg0
  obtain ⟨e,he⟩ := Finset.card_pos.mp hspos
  have heb := mem_filter.mp he
  have hsb : StrictMono b := heb.2 ▸ (mem_filter.mp heb.1).2
  refine ⟨sig b,b,hsb,?_,?_,?_⟩
  · simpa only [Nat.mul_assoc,d] using hg.trans (Nat.mul_le_mul_left 2 hbest)
  · intro x hx t
    exact congrArg Fin.val (congrFun (mem_filter.mp hx).2 t)
  · intro x hx y hy t s hts
    have h1 := congrFun (mem_filter.mp hx).2 t
    have h2 := congrFun (mem_filter.mp hy).2 s
    exact hbinMono.reflect_lt (show bin (q x t) < bin (q y s) from h1.trans_lt ((hsb hts).trans_eq h2.symm))


/-- Vertex-set form of the separated-interval lemma. `x` is any one-dimensional
coordinate that is injective on the finite vertex set. -/
theorem separatedFourClasses {V H : Type*} [Fintype V] [Fintype H]
    {K : ℕ} (hk : 0 < K) (hn : 4*K ≤ Fintype.card V) (x : V → ℝ)
    (hx : Function.Injective x) (pkt : H → Finset V) (h4 : ∀ e, (pkt e).card = 4)
    (hlin : ∀ {e f a b}, a ∈ pkt e → b ∈ pkt e → a ∈ pkt f → b ∈ pkt f → a ≠ b → e = f)
    (hd : (Fintype.card V)^2 ≤ K * Fintype.card H) :
    ∃ (F : Finset H) (A : Fin 4 → Finset V),
      Fintype.card H ≤ (2 * (4*K+1)^4) * F.card ∧
      (∀ i j : Fin 4, i < j → ∀ a ∈ A i, ∀ b ∈ A j, x a < x b) ∧
      (∀ e ∈ F, ∀ i, ∃ v ∈ A i, v ∈ pkt e) := by
  classical
  let X := (univ : Finset V).image x
  have hX : X.card = Fintype.card V := by simp [X, card_image_of_injective _ hx]
  let rx (v : V) : X := ⟨x v, mem_image_of_mem _ (mem_univ _)⟩
  let r : V ↪ Fin (Fintype.card V) := ⟨fun v => (X.orderIsoOfFin hX).symm (rx v), by
    intro a b h
    exact hx (congrArg Subtype.val ((X.orderIsoOfFin hX).symm.injective h))⟩
  let t (e : H) := (pkt e).map r
  have ht (e : H) : (t e).card = 4 := by simpa [t] using h4 e
  let q (e : H) (i : Fin 4) := ((t e).orderIsoOfFin (ht e) i).val
  have hq (e : H) : StrictMono (q e) := ((t e).orderIsoOfFin (ht e)).strictMono
  have hqt (e : H) (i : Fin 4) : ∃ v ∈ pkt e, r v = q e i :=
    mem_map.mp (((t e).orderIsoOfFin (ht e) i).prop)
  choose v hv hvq using hqt
  have hpair {e f : H} {i j k l : Fin 4} (hij : i < j) (_ : k < l)
      (h1 : q e i = q f k) (h2 : q e j = q f l) : e = f := by
    have he1 : v e i = v f k := r.injective ((hvq e i).trans (h1.trans (hvq f k).symm))
    have he2 : v e j = v f l := r.injective ((hvq e j).trans (h2.trans (hvq f l).symm))
    apply hlin (hv e i) (hv e j) (he1.symm ▸ hv f k) (he2.symm ▸ hv f l)
    intro he
    exact (hq e hij).ne ((hvq e i).symm.trans ((congrArg r he).trans (hvq e j)))
  obtain ⟨F, _, _, hF, -, hsep⟩ := rankSeparatedOfDense hk hn q hq (fun h1 h2 => hpair h1 h2) hd
  let A (i : Fin 4) := F.image (fun e => v e i)
  refine ⟨F, A, hF, ?_, ?_⟩
  · intro i j hij a ha b hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
    have hr : r (v e i) < r (v f j) := by rw [hvq,hvq]; exact hsep e he f hf i j hij
    exact (X.orderIsoOfFin hX).symm.lt_iff_lt.mp hr
  · intro e he i
    exact ⟨v e i, mem_image_of_mem _ he, hv e i⟩

#print axioms separatedFourClasses
end Erdos101.OrderedSectors
