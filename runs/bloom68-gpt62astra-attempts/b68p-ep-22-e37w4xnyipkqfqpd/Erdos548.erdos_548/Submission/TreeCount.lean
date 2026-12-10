import Submission.WordCount
import Submission.TreeOrder
import Submission.Scan
import Submission.WordPerm
import Submission.Reroot
import Submission.Decode

/-!
# Counting stopped scans

Remove a leaf, rooting the rest of the tree at that leaf's parent (role `0`).
Scan a permutation of the host vertices greedily in parent-first order, starting
at its first symbol. Mark a neighbor of the first symbol. If the scan completes
strictly before the mark, the mark restores the leaf. Otherwise the unfinished
step, together with a *rearrangement of the same permutation*, encodes the word
and its mark. There are only `k-1` possible unfinished steps.
-/

namespace ESCount
open SimpleGraph

private theorem copy_of_labels {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
    (e : Fin (k+1) ≃ Fin (k+1)) (p : ℕ → ℕ)
    (hpT : ∀ {i j : Fin (k+1)}, T.Adj (e i) (e j) →
      (0 < i.val ∧ p i.val = j.val) ∨ (0 < j.val ∧ p j.val = i.val))
    (a : ℕ → Fin n) (hinj : Function.Injective (fun i : Fin (k+1) => a i.val))
    (hedge : ∀ i, 0 < i → i ≤ k → G.Adj (a (p i)) (a i)) : T ⊑ G := by
  let f : T →g G := {
    toFun := fun v => a (e.symm v).val
    map_rel' := by
      intro v w h
      have h' : T.Adj (e (e.symm v)) (e (e.symm w)) := by simpa using h
      rcases hpT h' with ⟨hi, hp⟩ | ⟨hi, hp⟩
      · simpa only [hp] using (hedge _ hi (Nat.le_of_lt_succ (e.symm v).isLt)).symm
      · simpa only [hp] using hedge _ hi (Nat.le_of_lt_succ (e.symm w).isLt) }
  exact ⟨f.toCopy (hinj.comp e.symm.injective)⟩

/-- Through the mark the input reads `a₀ B₁ a₁ ... Bⱼ aⱼ`. Here `aⱼ` is the
mark, not necessarily a neighbor of the unfinished pivot `a(p j)`. -/
private structure Stop {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ → ℕ) (q : Marked G) (j : ℕ) where
  a : ℕ → Fin n
  B : ℕ → List (Fin n)
  U : List (Fin n)
  spell : q.val.1.val = a 0 :: (body a B (orig j) ++ U)
  mark : q.val.2 = a j
  fence : G.Adj (a 0) (a j)
  step : ∀ i, 0 < i → i < j → G.Adj (a (p i)) (a i)
  miss : ∀ i, 0 < i → i ≤ j → ∀ z ∈ B i, ¬ G.Adj (a (p i)) z

private theorem has_stop {n k : ℕ} (hk : 0 < k) {T : SimpleGraph (Fin (k+1))}
    {G : SimpleGraph (Fin n)} (hnT : ¬ T ⊑ G) (e : Fin (k+1) ≃ Fin (k+1))
    (p : ℕ → ℕ) (hlast : p k = 0) (hp : ∀ i, 0 < i → i ≤ k → p i < i)
    (hpT : ∀ {i j : Fin (k+1)}, T.Adj (e i) (e j) →
      (0 < i.val ∧ p i.val = j.val) ∨ (0 < j.val ∧ p j.val = i.val)) (q : Marked G) :
    ∃ i : Fin (k-1), Nonempty (Stop G p q (i.val+1)) := by
  obtain ⟨x, t, hword, hf⟩ := q.property
  have hm := (q.val.1.property.mem_iff.mpr (List.mem_finRange q.val.2))
  rw [hword] at hm
  obtain ⟨pre, U, ht, _⟩ := List.eq_append_cons_of_mem ((List.mem_cons.mp hm).resolve_left hf.ne.symm)
  obtain ⟨j, a, B, hj, hjk, h0, hjf, hpre, hstep, hmiss⟩ :=
    stopped_scan G p k hk hp x q.val.2 pre
  have hspell : q.val.1.val = a 0 :: (body a B (orig j) ++ U) := by
    rw [← hpre, List.append_assoc, List.singleton_append, ← ht, h0, hword]
  have hf' : G.Adj (a 0) (a j) := h0 ▸ hjf ▸ hf
  have hjlt : j < k := by
    rcases lt_or_eq_of_le hjk with h | rfl
    · exact h
    exfalso
    apply hnT
    have hnodup := q.val.1.property.symm.nodup (List.nodup_finRange n)
    rw [hspell] at hnodup
    apply copy_of_labels e p hpT a (orig_labels_injective a B U j hnodup)
    intro i hi hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact hstep i hi h
    · simpa only [hlast] using hf'
  have hr : Stop G p q j := ⟨a, B, U, hspell, hjf.symm, hf', hstep, hmiss hjlt⟩
  refine ⟨⟨j-1, by omega⟩, ?_⟩
  simpa only [show j-1+1=j by omega] using (Nonempty.intro hr)

private structure Test (p : ℕ → ℕ) (j : ℕ) where
  L : List (ℕ × ℕ)
  ordered : Ordered p [p j] L
  ids : (L.map Prod.fst).Perm (List.range' 1 j)
  vs : (p j :: L.map Prod.snd).Perm (List.range (j+1))
  step : ∀ t ∈ L, (∃ i, 0 < i ∧ i < j ∧ ((p t.1 = p i ∧ t.2 = i) ∨
    (p t.1 = i ∧ t.2 = p i))) ∨ (p t.1 = 0 ∧ t.2 = j)

private theorem mk_test (p : ℕ → ℕ) (j : ℕ) (hj : 0 < j) (hp : ∀ i, 0 < i → i ≤ j → p i < i) :
    Nonempty (Test p j) := by
  obtain ⟨L, ho, hids, hvs, hstep⟩ := reroot_schedule p j hj hp
  exact ⟨⟨L, ho, hids, hvs, hstep⟩⟩

section Encoding
variable {n j : ℕ} {G : SimpleGraph (Fin n)} {p : ℕ → ℕ}
private def Stop.code {q : Marked G} (r : Stop G p q j) (d : Test p j) : Word n :=
  ⟨r.a (p j) :: (body r.a r.B d.L ++ r.U),
    (recode_perm r.a r.B r.U (p j) j d.L d.ids d.vs).trans (r.spell ▸ q.val.1.property)⟩

private theorem Stop.good_steps {q : Marked G} (r : Stop G p q j) (d : Test p j) :
    ∀ t ∈ d.L, G.Adj (r.a (p t.1)) (r.a t.2) := by
  intro t ht
  rcases d.step t ht with ⟨i, hi, hij, h⟩ | ⟨h1, h2⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact r.step i hi hij
    · exact (r.step i hi hij).symm
  · simpa only [h1, h2] using r.fence

private theorem Stop.skips {q : Marked G} (r : Stop G p q j) (d : Test p j) :
    ∀ t ∈ d.L, ∀ z ∈ r.B t.1, ¬ G.Adj (r.a (p t.1)) z := by
  intro t ht
  have h := List.mem_range'_1.mp (d.ids.mem_iff.mp (List.mem_map_of_mem ht (f := Prod.fst)))
  exact r.miss t.1 (by omega) (by omega)

private theorem Stop.determine {q q' : Marked G} (r : Stop G p q j) (r' : Stop G p q' j)
    (d : Test p j) (he : r.code d = r'.code d) : q = q' := by
  obtain ⟨hw, hf⟩ := decode_stage G p j d.L d.ordered d.ids d.vs r.a r'.a r.B r'.B r.U r'.U
    (r.good_steps d) (r'.good_steps d) (r.skips d) (r'.skips d) (congrArg Subtype.val he)
  exact Subtype.ext (Prod.ext (Subtype.ext (r.spell.trans (hw.trans r'.spell.symm)))
    (r.mark.trans (hf.trans r'.mark.symm)))
end Encoding

private theorem count_by_codes {D I W : Type*} [Finite I] [Finite W] (R : I → D → W → Prop)
    (h : ∀ d, ∃ i w, R i d w) (det : ∀ i w d d', R i d w → R i d' w → d = d') :
    Nat.card D ≤ Nat.card I * Nat.card W := by
  classical
  choose i w hw using h
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun d => (i d, w d))
  intro d d' he
  obtain ⟨hi, he'⟩ := Prod.mk.inj he
  have h1 := hw d
  rw [hi, he'] at h1
  exact det _ _ _ _ h1 (hw d')

/-- The extremal inequality: every marked permutation in a tree-free host
can be charged to an unfinished step and an unmarked permutation. -/
theorem tree_free_bound {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (T : SimpleGraph (Fin (k+1)))
    (hT : T.IsTree) (G : SimpleGraph (Fin n)) (hfree : ¬ T ⊑ G) :
    2 * G.edgeSet.ncard ≤ (k-1) * n := by
  classical
  obtain ⟨e, p, hlast, hp, hpT⟩ := tree_order hk T hT
  let d (i : Fin (k-1)) : Test p (i.val+1) := Classical.choice <|
    mk_test p _ (by omega) (fun t ht hti => hp t ht (by omega))
  let R (i : Fin (k-1)) (q : Marked G) (w : Word n) : Prop :=
    ∃ r : Stop G p q (i.val+1), r.code (d i) = w
  let _ := words_finite n
  have hb := count_by_codes R (fun q => by
    obtain ⟨i, ⟨r⟩⟩ := has_stop hk hfree e p hlast hp hpT q
    exact ⟨i, r.code (d i), r, rfl⟩) (fun i w q q' h h' => by
    obtain ⟨r, hr⟩ := h
    obtain ⟨r', hr'⟩ := h'
    exact r.determine r' (d i) (hr.trans hr'.symm))
  rw [Nat.card_fin] at hb
  have hb' := Nat.mul_le_mul_left n hb
  rw [marked_count hn, ← Nat.mul_assoc, Nat.mul_comm n (k-1)] at hb'
  exact Nat.le_of_mul_le_mul_right hb' (word_card_pos n)

end ESCount
