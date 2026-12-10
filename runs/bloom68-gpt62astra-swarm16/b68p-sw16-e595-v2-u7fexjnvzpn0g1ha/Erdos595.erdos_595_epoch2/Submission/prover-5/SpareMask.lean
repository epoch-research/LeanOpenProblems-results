import Submission.OrdinalRamsey

/-! # Selecting a spare mask for every coordinate

Choose an alphabet large enough that a prescribed family of profiles cannot
track every other coordinate of a mask. Profiles are preserved while agreement
with one common mask is restricted to any specified singleton.
-/
namespace Erdos595.Mask
open Function Cardinal
open scoped Cardinal
universe u

/-- A large free set for a bounded family of unary maps. -/
private theorem exists_free_alphabet (I D : Type u) :
    ∃ K : Type u, Nonempty K ∧ ∀ F : D → K → K,
      ∃ v : I → K, ∀ i j : I, i ≠ j → ∀ d, F d (v i) ≠ v j := by
  classical
  let b := max (#I) ℵ₀
  have hb : ℵ₀ ≤ b := le_max_right ..
  let Y := b.ord.ToType
  have hmk : #Y = b := mk_ord_toType _
  have hI : #I ≤ #Y := hmk ▸ le_max_left _ _
  obtain ⟨e : I ↪ Y⟩ := hI
  haveI : NoMaxOrder Y := Cardinal.noMaxOrder hb
  haveI : Infinite Y := Cardinal.infinite_iff.mpr (hmk ▸ hb)
  obtain ⟨o, ho⟩ := ER.homogeneous b.ord ((D → Prop) × (D → Prop)) 2
  have hN : Nonempty o.ToType := by
    obtain ⟨g, _, _⟩ := ho (fun _ => (fun _ => False, fun _ => False))
    exact ⟨g (Classical.arbitrary Y)⟩
  refine ⟨o.ToType,hN,fun F => ?_⟩
  let p (t : Fin 2 → o.ToType) : (D → Prop) × (D → Prop) :=
    (fun d => F d (t 0) = t 1, fun d => F d (t 1) = t 0)
  obtain ⟨g, c, hg⟩ := ho p
  have h {a b : Y} (hab : a < b) (d : D) :
      ((F d (g a) = g b) ↔ c.1 d) ∧ ((F d (g b) = g a) ↔ c.2 d) := by
    have hm : StrictMono ![a,b] := Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact hab)
    have he := hg ![a,b] hm
    exact ⟨iff_of_eq (congrArg (fun z => z.1 d) he), iff_of_eq (congrArg (fun z => z.2 d) he)⟩
  refine ⟨fun i => g (e i), fun i j hij d eq => ?_⟩
  rcases lt_or_gt_of_ne (e.injective.ne hij) with hij' | hji'
  · obtain ⟨k,hk⟩ := exists_gt (e j)
    have eq' := (h (hij'.trans hk) d).1.mpr ((h hij' d).1.mp eq)
    exact hk.ne (g.injective (eq.symm.trans eq'))
  · obtain ⟨k,hk⟩ := exists_gt (e i)
    have hit := (h hji' d).2.mp eq
    exact hij (e.injective (g.injective (((h hk d).2.mpr hit).symm.trans ((h (hji'.trans hk) d).2.mpr hit))))

/-- For every site `i`, we can replace the main mask `v` by one which agrees
with `v` only at `i`, preserving the profile viewed at `i`. -/
theorem exists_alphabet (I P : Type u) : ∃ K : Type u, Nonempty K ∧
    ∀ f : I → (I → K) → P, ∃ v : I → K, ∀ i : I,
      ∃ w : I → K, (∀ j, w j = v j ↔ j = i) ∧ f i w = f i v := by
  classical
  obtain ⟨K,hK,h⟩ := exists_free_alphabet I (I × I × P)
  let _ : Inhabited K := Classical.inhabited_of_nonempty hK
  refine ⟨K,hK,fun f => ?_⟩
  let E (i : I) (k : K) (p : P) := ∃ w : I → K, w i = k ∧ f i w = p
  let rep (i : I) (k : K) (p : P) : I → K := if he : E i k p then he.choose else default
  let F (q : I × I × P) (k : K) : K := rep q.1 k q.2.2 q.2.1
  obtain ⟨v,hv⟩ := h F
  refine ⟨v, fun i => ?_⟩
  have he : E i (v i) (f i v) := ⟨v,rfl,rfl⟩
  have hr : rep i (v i) (f i v) i = v i ∧ f i (rep i (v i) (f i v)) = f i v := by
    simpa only [rep, dif_pos he] using he.choose_spec
  refine ⟨_,fun j => ⟨fun eq => ?_,fun e => e ▸ hr.1⟩,hr.2⟩
  by_contra hji
  exact hv i j (Ne.symm hji) (i,j,f i v) eq

end Erdos595.Mask
