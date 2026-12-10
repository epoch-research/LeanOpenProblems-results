import Submission.FanChain
import Submission.PinPattern

/-! # Packing fresh routes into a pinned biclique -/

open Finset Function SimpleGraph

namespace Erdos571.Fan

variable {V : Type*}

/-- The vertices of a link in their order, including its two old endpoints. -/
private def link {s : ℕ} (x : V) (m : Fin s → V) (y : V) : Fin (s + 2) → V :=
  Fin.cons x (Fin.snoc m y)

/-- Extract the indexed interior from a route; the endpoints may themselves be blocked. -/
private theorem routeInterior {G : SimpleGraph V} {s : ℕ} {x y : V} {B : Finset V}
    (hr : HasRoute G (s + 1) x y B) :
    ∃ m : Fin s ↪ V, (∀ i : Fin (s + 1), G.Adj (link x m y i.castSucc) (link x m y i.succ)) ∧
      ∀ i, m i ∉ B := by
  obtain ⟨tail, hd, hc, hl, he, hf⟩ := hr
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp he
  have hs : l.length = s := by simpa using hl
  subst s
  have hn : l.Nodup := (List.nodup_cons.mp hd).2.of_append_left
  let m : Fin l.length ↪ V := ⟨l.get, List.nodup_iff_injective_get.mp hn⟩
  have hv : List.ofFn (link x m y) = x :: (l ++ [y]) := by
    rw [link, List.ofFn_cons, List.ofFn_succ_last]
    simp [m]
  rw [List.dropLast_concat] at hf
  refine ⟨m, ?_, fun i => hf _ (l.get_mem i)⟩
  rw [← hv] at hc
  exact fun i => List.isChain_ofFn.mp hc i.val (by omega)

/-- Pack a family of tuples one index at a time. A partial assignment on `A` uses at
most `card (E × I)` slots, independently of the host and of the order of insertion. -/
private theorem pack {E I : Type*} [Fintype E] [Fintype I] (R : Finset V)
    (P : E → (I → V) → Prop)
    (h : ∀ (e : E) (B : Finset V), B.card ≤ R.card + Fintype.card (E × I) →
      ∃ u : I ↪ V, P e u ∧ ∀ i, u i ∉ B) :
    ∃ m : E × I ↪ V, (∀ t, m t ∉ R) ∧ ∀ e, P e (fun i => m (e, i)) := by
  classical
  -- The total function is only constrained on `A`; its other values are never blocked.
  have partialPack (A : Finset E) : ∃ g : E → I ↪ V,
      (∀ e ∈ A, P e (g e) ∧ ∀ i, g e i ∉ R) ∧
      ∀ e ∈ A, ∀ d ∈ A, ∀ i j, g e i = g d j → (e, i) = (d, j) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun e => (h e ∅ (by simp)).choose, by simp, by simp⟩
    | insert e A he ih =>
      obtain ⟨g, hg, hi⟩ := ih
      let used := (A ×ˢ (univ : Finset I)).image (fun t : E × I => g t.1 t.2)
      have hcard : used.card ≤ Fintype.card (E × I) :=
        card_image_le.trans (A ×ˢ (univ : Finset I)).card_le_univ
      obtain ⟨u, hu, hf⟩ := h e (R ∪ used)
        ((card_union_le ..).trans (Nat.add_le_add_left hcard _))
      have cross (d) (hd : d ∈ A) (i j : I) : u i ≠ g d j := by
        apply (ne_of_mem_of_not_mem _ (hf i)).symm
        exact mem_union_right R (mem_image_of_mem _ (mk_mem_product hd (mem_univ j)))
      let g' := update g e u
      have newVal : g' e = u := update_self ..
      have oldVal (d) (hd : d ∈ A) : g' d = g d := update_of_ne (ne_of_mem_of_not_mem hd he) ..
      refine ⟨g', ?_, ?_⟩
      · intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · rw [newVal]
          exact ⟨hu, fun i hmem => hf i (mem_union_left _ hmem)⟩
        · rw [oldVal d hd]
          exact hg d hd
      · intro d hd q hq i j eq
        rcases mem_insert.mp hd with rfl | hdA <;> rcases mem_insert.mp hq with rfl | hqA
        · rw [newVal] at eq
          exact Prod.ext rfl (u.injective eq)
        · rw [newVal, oldVal q hqA] at eq
          exact (cross q hqA i j eq).elim
        · rw [oldVal d hdA, newVal] at eq
          exact (cross d hdA j i eq.symm).elim
        · rw [oldVal d hdA, oldVal q hqA] at eq
          exact hi d hdA q hqA i j eq
  obtain ⟨g, hg, hi⟩ := partialPack univ
  let m : E × I ↪ V := ⟨fun t => g t.1 t.2, fun t t' =>
    hi t.1 (mem_univ _) t'.1 (mem_univ _) t.2 t'.2⟩
  exact ⟨m, fun t => (hg t.1 (mem_univ _)).2 t.2, fun e => (hg e (mem_univ _)).1⟩

open Erdos571.TwoPin

/-- With the poles and old labels reserved, `h*h*s` more blockers suffice to route
all `h*h` links without reusing any interior label. -/
theorem model_of_routes (h s : ℕ) (G : SimpleGraph V) (f : (Fin 2 ⊕ (Fin h ⊕ Fin h)) ↪ V)
    (hL : ∀ a : Fin h, G.Adj (f (.inl 0)) (f (.inr (.inl a))))
    (hR : ∀ b : Fin h, G.Adj (f (.inl 1)) (f (.inr (.inr b))))
    (hr : ∀ (a b : Fin h) (B : Finset V), B.card ≤ 2 + 2 * h + h * h * s →
      HasRoute G (s + 1) (f (.inr (.inl a))) (f (.inr (.inr b))) B) :
    (biclique h).pinned s ⊑ G := by
  classical
  let R := univ.map f
  have hRcard : R.card = 2 + 2 * h := by simp [R, two_mul]
  let path (e : Fin h × Fin h) (u : Fin s → V) :=
    link (f (.inr (.inl e.1))) u (f (.inr (.inr e.2)))
  let P (e : Fin h × Fin h) (u : Fin s → V) :=
    ∀ i : Fin (s + 1), G.Adj (path e u i.castSucc) (path e u i.succ)
  obtain ⟨m, hmR, hm⟩ := pack R P fun e B hB => routeInterior <| hr e.1 e.2 B (by
    simpa only [hRcard, Fintype.card_prod, Fintype.card_fin] using hB)
  -- Regroup the node type into reserved labels and edge-indexed interior slots.
  let assoc := (Equiv.sumAssoc (Fin 2) (Fin h ⊕ Fin h) ((Fin h × Fin h) × Fin s)).symm
  let F : Node (Fin h ⊕ Fin h) (Fin h × Fin h) s → V := Sum.elim f m ∘ assoc
  have hF : Injective F := (f.injective.sumElim m.injective fun a t =>
    ne_of_mem_of_not_mem (mem_map_of_mem f (mem_univ a)) (hmR t)).comp assoc.injective
  apply (biclique h).pinned_contained F hF
  · rintro (a | b)
    exacts [hL a, hR b]
  · intro e i
    have hp : F ∘ (biclique h).point s e = path e (fun j => m (e, j)) := by
      rw [Pattern.point, Fin.comp_cons, Fin.comp_snoc]
      rfl
    change G.Adj ((F ∘ (biclique h).point s e) i.castSucc) ((F ∘ (biclique h).point s e) i.succ)
    rw [hp]
    exact hm e i

/-- Uniform bounded-blocker criterion for a pinned subdivided biclique. -/
theorem model (h s : ℕ) : ∃ cap : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : (Fin 2 ⊕ (Fin h ⊕ Fin h)) ↪ V),
    (∀ a : Fin h, G.Adj (f (.inl 0)) (f (.inr (.inl a)))) →
    (∀ b : Fin h, G.Adj (f (.inl 1)) (f (.inr (.inr b)))) →
    (∀ (a b : Fin h) (B : Finset V), B.card ≤ cap →
      HasRoute G (s + 1) (f (.inr (.inl a))) (f (.inr (.inr b))) B) →
    (biclique h).pinned s ⊑ G := by
  refine ⟨2 + 2 * h + h * h * s, ?_⟩
  intro V _ G f hL hR hr
  exact model_of_routes h s G f hL hR hr

end Erdos571.Fan
