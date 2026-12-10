import Submission.Upper.FourMarks

/-! Disjoint *retained* witnesses amplify one pivot fiber. Each second ray
escapes the first ray's exception set. Marks are chosen only after forming
these ordered doubles. -/

namespace Erdos571.Local.Four
open Finset SimpleGraph Batch Bounce Pool

variable {V : Type} {G : SimpleGraph V}
abbrev Double (G : SimpleGraph V) := Path G × Path G

structure Twin (cut : ℕ → ℕ) (x : V) (e : Double G) : Prop where
  first : pivot e.1 = x
  second : pivot e.2 = x
  shared : leaf e.1 = leaf e.2
  light₁ : LightTo cut 2 e.1
  light₂ : LightTo cut 2 e.2

lemma Twin.swap {cut : ℕ → ℕ} {x : V} {e : Double G} (h : Twin cut x e) : Twin cut x e.swap :=
  ⟨h.second,h.first,h.shared.symm,h.light₂,h.light₁⟩

open Classical in
/-- The lower bound is linear in the freely prescribed `K`; its denominator
is independent of `K`. `U` is the earlier filter. -/
theorem marked_doubles [Fintype V] [DecidableRel G.Adj] {cut : ℕ → ℕ} {D B K k g s : ℕ}
    (deg : ∀ v, G.degree v ≤ D) (P : Finset (Path G)) (x : V) (U E : V → Finset V)
    (exc : ∀ b, (E b).card ≤ B) (filt : ∀ p ∈ P, leaf p ∈ U (ray p))
    (raw : ∀ p ∈ P, RichEnds G 3 s (leaf p) (pivot p)) (light : ∀ p ∈ P, LightTo cut 2 p)
    (pre : ∀ p ∈ P, D ≤ k*(binAt P initial (initial p)).card ∧ 2*g ≤ (binAt P initial (initial p)).card)
    (pack : ∀ p ∈ P, Packed (fun q ↦ q ∈ P ∧ ends q = ends p) (B+1+K)) :
    ∃ A : V → Finset V, (∀ z, A z ⊆ G.neighborFinset z) ∧ ∃ F : Finset (Double G),
      K*(binAt P pivot x).card ≤ ((2*k)^g)^2 * F.card ∧
      ∀ e ∈ F, Twin cut x e ∧ leaf e.1 ∈ U (ray e.1) ∧ ray e.2 ∉ E (ray e.1) ∧
        (A (center e.1)).card = g ∧ (A (center e.2)).card = g ∧
        ∀ v ∈ A (center e.1) ∪ A (center e.2), RichEnds G 3 s v (leaf e.1) := by
  classical
  let base := binAt P pivot x
  let H := (base ×ˢ P).filter fun e ↦ pivot e.2 = x ∧ leaf e.1 = leaf e.2 ∧ center e.1 ≠ center e.2 ∧ ray e.2 ∉ E (ray e.1)
  have read {e : Double G} (he : e ∈ H) : e.1 ∈ P ∧ e.2 ∈ P ∧ Twin cut x e ∧ center e.1 ≠ center e.2 ∧ ray e.2 ∉ E (ray e.1) := by
    obtain ⟨hm,hx,hy,ne,avoid⟩ := mem_filter.mp he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    obtain ⟨hp,hp'⟩ := mem_bin.mp h₁
    exact ⟨hp,h₂,⟨hp',hx,hy,light _ hp,light _ h₂⟩,ne,avoid⟩
  have many : K*base.card ≤ H.card := by
    apply mul_card_image_le_card_of_maps_to (f := Prod.fst) (fun _ he ↦ (mem_product.mp (mem_filter.mp he).1).1)
    intro p hp; let F := H.filter fun e ↦ e.1 = p
    by_contra! small
    change F.card < K at small
    let T := (E (ray p) ∪ {center p}) ∪ F.image (fun e ↦ ray e.2)
    have size : T.card < B+1+K := (card_union_le ..).trans_lt <| (Nat.add_le_add (card_union_le ..) card_image_le).trans_lt (by
      have := exc (ray p); rw [card_singleton]; omega)
    obtain ⟨q,⟨hq,heq⟩,away⟩ := avoid_of_packed (pack p (mem_bin.mp hp).1) T size
    have neq : center p ≠ center q := by
      intro eq; apply away 2 (by decide) (by decide); change center q ∈ T; rw [← eq]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    have miss : ray q ∉ E (ray p) := fun hi ↦ away 1 (by decide) (by decide) (mem_union_left _ (mem_union_left _ hi))
    have hit : (p,q) ∈ H := mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,(congrArg Prod.snd heq).trans (mem_bin.mp hp).2,
      (congrArg Prod.fst heq).symm,neq,miss⟩
    exact away 1 (by decide) (by decide) (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hit,rfl⟩ : (p,q) ∈ F)))
  let pool (p : Path G) := (binAt P initial (initial p)).image pivot
  have init_eq {p q : Path G} (eq : initial p = initial q) (j : ℕ) (hj : j ≤ 2) : p.get j = q.get j := by
    simpa only [initial_get _ hj] using congrArg (fun r ↦ r.get j) eq
  have inc {p : Path G} {z : V} (hz : z ∈ pool p) : z ∈ G.neighborFinset (center p) ∧ RichEnds G 3 s z (leaf p) := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz; obtain ⟨hm,eq⟩ := mem_bin.mp hq
    have e₁ : center q = center p := init_eq eq 2 le_rfl
    have e₂ : leaf q = leaf p := init_eq eq 0 (by decide)
    rw [← e₁,← e₂]; exact ⟨(G.mem_neighborFinset ..).mpr (center_adj q),Middle.rich_reverse (raw q hm)⟩
  have legal (p : Path G) (hp : p ∈ P) : pool p ⊆ G.neighborFinset (center p) ∧
      (G.neighborFinset (center p)).card ≤ k*(pool p).card ∧ 2*g ≤ (pool p).card := by
    have same : (pool p).card = (binAt P initial (initial p)).card := card_image_of_injOn (fun q hq r hr eq ↦
      eq_of_initial_last ((mem_bin.mp hq).2.trans (mem_bin.mp hr).2.symm) eq)
    rw [same]; exact ⟨fun _ hz ↦ (inc hz).1,(deg _).trans (pre p hp).1,(pre p hp).2⟩
  obtain ⟨A,hA,F,sub,mass,marked⟩ := common_marks H (fun z ↦ G.neighborFinset z) (fun e ↦ center e.1) (fun e ↦ center e.2)
    (fun e ↦ pool e.1) (fun e ↦ pool e.2) (fun _ he ↦ (read he).2.2.2.1)
    (fun e he ↦ legal e.1 (read he).1) (fun e he ↦ legal e.2 (read he).2.1)
  refine ⟨A,hA,F,many.trans mass,?_⟩
  intro e he; obtain ⟨hp,_,hh,_,miss⟩ := read (sub he); obtain ⟨s₁,m₁,s₂,m₂⟩ := marked e he
  refine ⟨hh,filt _ hp,miss,s₁,s₂,?_⟩
  intro v hv; rcases mem_union.mp hv with hw | hu
  · exact (inc (m₁ hw)).2
  · rw [hh.shared]; exact (inc (m₂ hu)).2

end Erdos571.Local.Four
