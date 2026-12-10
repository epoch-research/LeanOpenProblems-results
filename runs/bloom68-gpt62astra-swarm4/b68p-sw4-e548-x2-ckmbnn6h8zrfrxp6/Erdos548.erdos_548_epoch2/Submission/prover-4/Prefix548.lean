import Submission.Schedule548
import Submission.BlockDecode548
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-!
# Parsing an order up to a marked neighbor

Start with the image of a rooted tree's first vertex and assign the remaining
labels in parent-before-child order. Stop at the marked host vertex if it occurs
before all tasks have succeeded. Each preceding assignment is separated from the
previous one by its list of rejected (nonneighbor) host vertices. Alternatively
all labels have been embedded before the mark and their images avoid the mark.
-/

namespace Erdos548.Scan
namespace Prefix

variable {α V : Type*}

/-- The labels `K` are already known; the remaining schedule is fresh and each
parent is available by the time of its task. -/
def Follows (K : List α) : List (α × α) → Prop
  | [] => True
  | (p,c) :: L => p ∈ K ∧ c ∉ K ∧ Follows (K ++ [c]) L

private theorem snoc_follows {K : List α} {L : List (α × α)} (h : Follows K L)
    (p c : α) (hp : p ∈ K ++ L.map Prod.snd) (hc : c ∉ K ++ L.map Prod.snd) :
    Follows K (L ++ [(p,c)]) := by
  induction L generalizing K with
  | nil => exact ⟨by simpa using hp, by simpa using hc, trivial⟩
  | cons e L ih =>
    rcases e with ⟨a,b⟩
    exact ⟨h.1, h.2.1, ih h.2.2 (by simpa [List.append_assoc] using hp)
      (by simpa [List.append_assoc] using hc)⟩

theorem follows_valid {r : α} {L : List (α × α)} (h : Valid r L) : Follows [r] L := by
  induction h with
  | nil => trivial
  | snoc hv hp hc ih =>
    exact snoc_follows ih _ _ (by simpa [nodes] using hp) (by simpa [nodes] using hc)

private theorem new_disjoint {K : List α} {L : List (α × α)} (h : Follows K L)
    {u : α} (hu : u ∈ K) {e : α × α} (he : e ∈ L) : e.2 ≠ u := by
  induction L generalizing K with
  | nil => simp at he
  | cons g L ih =>
    rcases g with ⟨a,b⟩
    rcases List.mem_cons.mp he with rfl | he
    · change b ≠ u
      exact fun hbu => h.2.1 (hbu.symm ▸ hu)
    · exact ih h.2.2 (List.mem_append_left _ hu) he

/-- Stop either at the mark or the first acceptable vertex. -/
private theorem first_mark {U : List V} {b : V} (hb : b ∈ U) (P : V → Prop) :
    ∃ D a W, U = D ++ a :: W ∧ (a = b ∨ P a) ∧ ∀ d ∈ D, d ≠ b ∧ ¬ P d := by
  classical
  induction U with
  | nil => simp at hb
  | cons v U ih =>
    by_cases hv : v = b ∨ P v
    · exact ⟨[], v, U, rfl, hv, by simp⟩
    · have hne : v ≠ b := fun h => hv (.inl h)
      obtain ⟨D,a,W,hr,ha,hD⟩ := ih ((List.mem_cons.mp hb).resolve_left hne.symm)
      refine ⟨v :: D, a, W, by rw [hr]; rfl, ha, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨hne, fun h => hv (.inr h)⟩
      · exact hD _ hd

/-- All remaining tasks succeed before the mark is reached. -/
def Complete (rel : V → V → Prop) (K : List α) (L : List (α × α))
    (x : α → V) (b : V) : Prop :=
  ∃ y : α → V, (∀ t ∈ K, y t = x t) ∧ (∀ e ∈ L, rel (y e.1) (y e.2)) ∧
    ((K ++ L.map Prod.snd).map y).Nodup ∧ ∀ t ∈ K ++ L.map Prod.snd, y t ≠ b

/-- The mark was encountered at the task `(z,w)` after accepting the prefix `P`.
Here `y w` is the mark, not necessarily an acceptable child at that task. -/
def Marked (rel : V → V → Prop) (K : List α) (L : List (α × α))
    (x : α → V) (U : List V) (b : V) : Prop :=
  ∃ (P : List (α × α)) (z w : α) (Q : List (α × α))
      (y : α → V) (B : α → List V) (W : List V),
    L = P ++ (z,w) :: Q ∧ (∀ t ∈ K, y t = x t) ∧ y w = b ∧
    (∀ e ∈ P, rel (y e.1) (y e.2)) ∧
    (∀ e ∈ P ++ [(z,w)], ∀ v ∈ B e.2, ¬ rel (y e.1) v) ∧
    U = Block.pack (P ++ [(z,w)]) Prod.snd y (B ∘ Prod.snd) W

private theorem scan {rel : V → V → Prop} {K : List α} {L : List (α × α)}
    (h : Follows K L) (x : α → V) {U : List V} {b : V}
    (hnd : (K.map x ++ U).Nodup) (hb : b ∈ U) :
    Complete rel K L x b ∨ Marked rel K L x U b := by
  classical
  induction L generalizing K x U with
  | nil =>
    left
    obtain ⟨hK, _, hdis⟩ := List.nodup_append.mp hnd
    refine ⟨x, by simp, by simp, by simpa using hK, ?_⟩
    simpa only [List.map_nil, List.append_nil] using fun t ht =>
      show x t ≠ b from hdis (x t) (List.mem_map_of_mem ht) b hb
  | cons e L ih =>
    rcases e with ⟨p,c⟩
    obtain ⟨hp,hc,hL⟩ := h
    obtain ⟨D,v,W,heq,hv,hD⟩ := first_mark hb (rel (x p))
    let f := Function.update x c v
    have hf (t : α) (ht : t ∈ K) : f t = x t :=
      Function.update_of_ne (show t ≠ c from fun het => hc (het ▸ ht)) ..
    have hfc : f c = v := Function.update_self ..
    rcases eq_or_ne v b with rfl | hne
    · right
      refine ⟨[], p, c, L, f, fun _ => D, W, rfl, hf, hfc, by simp, ?_, ?_⟩
      · intro g hg u hu
        obtain rfl : g = (p,c) := by simpa using hg
        simpa only [hf p hp] using (hD u hu).2
      · simpa only [List.nil_append, Block.pack, Function.comp_apply, hfc] using heq
    have hadj := hv.resolve_left hne
    have hbW : b ∈ W := by
      rw [heq, List.mem_append] at hb
      exact ((hb.resolve_left (fun h => (hD b h).1 rfl)) |> List.mem_cons.mp).resolve_left hne.symm
    have hbefore : (K.map x ++ v :: W).Nodup := by
      rw [heq] at hnd
      exact ((List.sublist_append_right D (v :: W)).append_left (K.map x)).nodup hnd
    have hmap : (K ++ [c]).map f = K.map x ++ [v] := by
      rw [List.map_append, List.map_congr_left (fun t ht => hf t ht)]
      simp [hfc]
    have hind := ih hL f (U := W) (by simpa only [hmap, List.append_assoc, List.singleton_append]
      using hbefore) hbW
    rcases hind with ⟨y,hy,hadjL,hndY,havoid⟩ | ⟨P,z,w,Q,y,B,W',hPQ,hy,hm,hadjP,hrej,hpack⟩
    all_goals have hyK (t : α) (ht : t ∈ K) : y t = x t :=
        (hy t (List.mem_append_left _ ht)).trans (hf t ht)
    all_goals have hyc : y c = v := (hy c (by simp)).trans hfc
    · left
      refine ⟨y, hyK, ?_, by simpa only [List.append_assoc, List.singleton_append, List.map_cons]
        using hndY, by simpa only [List.append_assoc, List.singleton_append, List.map_cons]
        using havoid⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simpa only [hyK p hp, hyc] using hadj
      · exact hadjL _ hg
    · right
      let B' := Function.update B c D
      have hBP (g : α × α) (hg : g ∈ P ++ [(z,w)]) : B' g.2 = B g.2 := by
        apply Function.update_of_ne
        apply new_disjoint hL (by simp : c ∈ K ++ [c])
        rw [hPQ]
        simpa using List.mem_append_left Q hg
      refine ⟨(p,c) :: P, z, w, Q, y, B', W', congrArg _ hPQ, hyK, hm, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · simpa only [hyK p hp, hyc] using hadj
        · exact hadjP _ hg
      · intro g hg u hu
        rcases List.mem_cons.mp hg with rfl | hg
        · simpa [hyK p hp] using (hD u (by simpa [B'] using hu)).2
        · exact hrej g hg u ((hBP g hg) ▸ hu)
      · have hrest : Block.pack (P ++ [(z,w)]) Prod.snd y (B' ∘ Prod.snd) W' =
            Block.pack (P ++ [(z,w)]) Prod.snd y (B ∘ Prod.snd) W' := by
          generalize hi : P ++ [(z,w)] = I at hBP ⊢
          clear hi
          induction I with
          | nil => rfl
          | cons g I it => simp [Block.pack, hBP g (List.mem_cons_self ..),
              it (fun a ha => hBP a (List.mem_cons_of_mem _ ha))]
        simpa only [List.cons_append, Block.pack, Function.comp_apply, show B' c = D from
          Function.update_self .., hyc, hrest, ← hpack] using heq

end Prefix

/-- The marked-prefix presentation used for repacking an order. The alternate
`Complete` case would already give an embedding avoiding the reserved mark. -/
theorem exists_marked_prefix {α V : Type*} (rel : V → V → Prop)
    {L : List (α × α)} {r : α} (hL : Valid r L) {a b : V} {U : List V}
    (hnd : (a :: U).Nodup) (hb : b ∈ U)
    (hno : ¬ ∃ x : α → V, x r = a ∧ (∀ e ∈ L, rel (x e.1) (x e.2)) ∧
      ((nodes r L).map x).Nodup ∧ ∀ t ∈ nodes r L, x t ≠ b) :
    ∃ (P : List (α × α)) (z w : α) (Q : List (α × α))
      (x : α → V) (B : α → List V) (W : List V),
      L = P ++ (z,w) :: Q ∧ x r = a ∧ x w = b ∧
      (∀ e ∈ P, rel (x e.1) (x e.2)) ∧
      (∀ e ∈ P ++ [(z,w)], ∀ v ∈ B e.2, ¬ rel (x e.1) v) ∧
      a :: U = x r :: Block.pack (P ++ [(z,w)]) Prod.snd x (B ∘ Prod.snd) W := by
  have h := Prefix.scan (rel := rel) (Prefix.follows_valid hL) (fun _ => a) (by simpa using hnd) hb
  rcases h with ⟨x,hx,hadj,hinj,havoid⟩ | ⟨P,z,w,Q,x,B,W,hL,hx,hm,hadj,hrej,hpack⟩
  · exact (hno ⟨x, hx r (by simp), hadj, hinj, havoid⟩).elim
  · have hr := hx r (List.mem_singleton_self _)
    exact ⟨P,z,w,Q,x,B,W,hL,hr,hm,hadj,hrej,by rw [hr,hpack]⟩

end Erdos548.Scan
