import Submission.Interfaces

/-! A family of paths larger than `j * H * D^(j-1)` has many heavy next-label
fibers. Iterating this observation supplies the branching needed to place a
rooted tree of order `H`, with its vertices at the last level in `Y`. -/

namespace E571
open Finset Function SimpleGraph
noncomputable section

namespace EndFanProof

private def cutoff (H D n : ℕ) : ℕ := n * H * D^(n-1)

private lemma cutoff_succ (H D n : ℕ) :
    cutoff H D (n+1) = H * D^n + D * cutoff H D n := by
  cases n with
  | zero => simp [cutoff]
  | succ n => simp [cutoff, pow_succ]; ring

private lemma sum_bound {α : Type} {A : Finset α} {c : α → ℕ} {M K : ℕ}
    (hA : A.card ≤ M) (hc : ∀ a ∈ A, c a ≤ K) : ∑ a ∈ A, c a ≤ M*K :=
  (sum_le_card_nsmul _ _ _ hc).trans (Nat.mul_le_mul_right K hA)

/-- If a prefix is heavy then more than `H` distinct next labels have heavy
fibers. Even the largest fiber has at most `D^n` completions. -/
private lemma many_heavy {α : Type} (A : Finset α) (c : α → ℕ) {H D n : ℕ}
    (hA : A.card ≤ D) (hc : ∀ a ∈ A, c a ≤ D^n)
    (hs : cutoff H D (n+1) < ∑ a ∈ A, c a) :
    H < (A.filter fun a ↦ cutoff H D n < c a).card := by
  classical
  by_contra! h
  apply hs.not_ge
  rw [cutoff_succ, ← sum_filter_add_sum_filter_not A (fun a ↦ cutoff H D n < c a) c]
  exact Nat.add_le_add (sum_bound h fun a ha ↦ hc a (mem_filter.mp ha).1)
    (sum_bound ((card_filter_le ..).trans hA) fun _ ha ↦ le_of_not_gt (mem_filter.mp ha).2)

variable {V : Type} {G : SimpleGraph V} {Y U : Finset V}

/-- Viability only stores what the embedding needs from a heavy prefix:
whatever set of at most `H` labels is occupied, there is a fresh viable child. -/
private def viable (G : SimpleGraph V) (Y U : Finset V) (H : ℕ) : ℕ → V → Prop
  | 0, x => x ∉ U ∧ x ∈ Y
  | n+1, x => x ∉ U ∧ ∀ B : Finset V, B.card ≤ H →
      ∃ y ∉ B, G.Adj x y ∧ viable G Y U H n y

private abbrev Valid (G : SimpleGraph V) (Y U : Finset V) (x : V) {n : ℕ} (f : Word V n) :=
  IsPath G f ∧ f 0 = x ∧ f (Fin.last n) ∈ Y ∧ ∀ i, f i ∉ U

private def tail {n : ℕ} (f : Word V (n+1)) : Word V n := fun i ↦ f i.succ

/-- Drop the fixed start and partition the suffixes by their new start.
No multiplicity is lost since the deleted coordinate is fixed. -/
private lemma split_paths [Fintype V] [DecidableRel G.Adj] {x : V} {n : ℕ}
    (S : Finset (Word V (n+1))) (hs : ∀ f ∈ S, Valid G Y U x f) :
    ∃ T : V → Finset (Word V n), S.card = ∑ y ∈ G.neighborFinset x, (T y).card ∧
      ∀ y, ∀ f ∈ T y, Valid G Y U y f := by
  classical
  let A := S.image tail
  refine ⟨fun y ↦ A.filter (fun f ↦ f 0 = y), ?_, ?_⟩
  · calc
      S.card = A.card := Eq.symm <| card_image_of_injOn (by
        intro f hf g hg hfg
        funext i
        exact Fin.cases ((hs f hf).2.1.trans (hs g hg).2.1.symm) (congrFun hfg) i)
      _ = _ := card_eq_sum_card_fiberwise (by
        intro f hf
        obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
        exact (G.mem_neighborFinset x _).mpr (by
          simpa only [tail, Fin.castSucc_zero, (hs g hg).2.1] using (hs g hg).1.2 (0 : Fin (n+1))))
  · intro y f hf
    obtain ⟨hf, hy⟩ := mem_filter.mp hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    obtain ⟨hp, _, hend, hav⟩ := hs g hg
    exact ⟨⟨hp.1.comp (Fin.succ_injective _), fun i ↦ hp.2 i.succ⟩, hy, hend,
      fun i ↦ hav i.succ⟩

/-- Simultaneous induction for the maximum fiber size and viability. Applied
to a child fiber, the induction hypothesis concerns only paths extending the
chosen next label. -/
private lemma count_viable [Fintype V] [DecidableRel G.Adj] {D : ℕ} (H : ℕ)
    (hD : ∀ x, G.degree x ≤ D) (n : ℕ) (x : V) (S : Finset (Word V n))
    (hs : ∀ f ∈ S, Valid G Y U x f) :
    S.card ≤ D^n ∧ (cutoff H D n < S.card → viable G Y U H n x) := by
  classical
  induction n generalizing x with
  | zero =>
    have sub : S ⊆ {fun _ ↦ x} := by
      intro f hf
      apply mem_singleton.mpr
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact (hs f hf).2.1
    refine ⟨by simpa using card_le_card sub, fun h ↦ ?_⟩
    obtain ⟨f,hf⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h)
    obtain ⟨_, rfl, he, hu⟩ := hs f hf
    exact ⟨hu 0, he⟩
  | succ n ih =>
    obtain ⟨T, hsum, hT⟩ := split_paths S hs
    have hb y := ih y (T y) (hT y)
    have hd : (G.neighborFinset x).card ≤ D := hD x
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hsum, pow_succ']
      exact sum_bound hd fun y _ ↦ (hb y).1
    · obtain ⟨f,hf⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h)
      refine ⟨(hs f hf).2.1 ▸ (hs f hf).2.2.2 0, fun B hB ↦ ?_⟩
      rw [hsum] at h
      have hm := many_heavy _ (fun y ↦ (T y).card) hd (fun y _ ↦ (hb y).1) h
      obtain ⟨y,hy,hyB⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_lt hm)
      obtain ⟨hadj, hh⟩ := mem_filter.mp hy
      exact ⟨y,hyB,(G.mem_neighborFinset x y).mp hadj,(hb y).2 hh⟩

/-- Discard initial levels until the remaining height is the height of the fan. -/
private lemma descend {H k n : ℕ} (hk : k ≤ n) :
    ∀ {x : V}, viable G Y U H n x → ∃ w, viable G Y U H k w := by
  induction n, hk using Nat.le_induction with
  | base => exact fun {x} hx ↦ ⟨x,hx⟩
  | succ n _ ih =>
    intro x hx
    obtain ⟨y,_,_,hy⟩ := hx.2 ∅ (by simp)
    exact ih hy

/-- Place a finite rooted tree. `level` is the number of steps remaining, so
parents have one more level than their children. In a parent-closed subset,
remove a deepest nonroot vertex, build the rest, and add it back while
forbidding the image of the entire previously embedded set. -/
private lemma embed_tree {T : Type} [Fintype T] (root : T) (par : T → T) (level : T → ℕ)
    (hpar : ∀ a, a ≠ root → level (par a) = level a + 1) (x : V)
    (hx : viable G Y U (Fintype.card T) (level root) x) :
    ∃ g : T ↪ V, (∀ a, viable G Y U (Fintype.card T) (level a) (g a)) ∧
      ∀ a, a ≠ root → G.Adj (g (par a)) (g a) := by
  classical
  have build (s : Finset T) (hc : ∀ a ∈ s, a ≠ root → par a ∈ s) :
      ∃ f : T → V, Set.InjOn f s ∧
        (∀ a ∈ s, viable G Y U (Fintype.card T) (level a) (f a)) ∧
        ∀ a ∈ s, a ≠ root → G.Adj (f (par a)) (f a) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hex : (s.erase root).Nonempty
      · obtain ⟨a,ha,hmin⟩ := (s.erase root).exists_min_image level hex
        obtain ⟨har,has⟩ := mem_erase.mp ha
        have closed (b : T) (hb : b ∈ s.erase a) (hbr : b ≠ root) : par b ∈ s.erase a := by
          have hbs := (mem_erase.mp hb).2
          refine mem_erase.mpr ⟨?_, hc b hbs hbr⟩
          intro hba
          have hm := hmin b (mem_erase.mpr ⟨hbr,hbs⟩)
          have hp := hpar b hbr
          rw [hba] at hp
          omega
        obtain ⟨f,hi,hv,he⟩ := ih (s.erase a) (erase_ssubset has) closed
        have hstep := hpar a har
        have hpa : par a ∈ s.erase a := by
          refine mem_erase.mpr ⟨?_,hc a has har⟩
          intro h
          rw [h] at hstep
          omega
        have hvp := hv (par a) hpa
        rw [hstep] at hvp
        obtain ⟨v,hfresh,hedge,hvv⟩ := hvp.2 ((s.erase a).image f)
          (card_image_le.trans (card_le_univ _))
        let g := update f a v
        have same {b : T} (hb : b ∈ s.erase a) : g b = f b := update_of_ne (mem_erase.mp hb).1 ..
        have newval : g a = v := update_self ..
        refine ⟨g, ?_, ?_, ?_⟩
        · rw [← insert_erase has, coe_insert, Set.injOn_insert (by simp)]
          refine ⟨hi.congr (fun b hb ↦ (same hb).symm), ?_⟩
          rintro ⟨b,hb,heq⟩
          exact hfresh (mem_image.mpr ⟨b,hb,by simpa only [same hb,newval] using heq⟩)
        · intro b hb
          by_cases h : b = a
          · subst b; rwa [newval]
          · have hbt := mem_erase.mpr ⟨h,hb⟩
            rw [same hbt]
            exact hv b hbt
        · intro b hb hbr
          by_cases h : b = a
          · subst b; rwa [same hpa,newval]
          · have hbt := mem_erase.mpr ⟨h,hb⟩
            rw [same hbt, same (closed b hbt hbr)]
            exact he b hbt hbr
      · have onlyRoot (a : T) (ha : a ∈ s) : a = root := by
          by_contra hn
          exact hex ⟨a,mem_erase.mpr ⟨hn,ha⟩⟩
        refine ⟨fun _ ↦ x, fun a ha b hb _ ↦ (onlyRoot a ha).trans (onlyRoot b hb).symm,
          fun a ha ↦ ?_, fun a ha hn ↦ (hn (onlyRoot a ha)).elim⟩
        rwa [onlyRoot a ha]
  obtain ⟨f,hi,hv,he⟩ := build univ (by simp)
  exact ⟨⟨f,fun a b h ↦ hi (mem_univ a) (mem_univ b) h⟩, fun a ↦ hv a (mem_univ a),
    fun a ↦ he a (mem_univ a)⟩

private def remaining {I E : Type} (r : ℕ) : FanV I E r → ℕ
  | .inl _ => r+1
  | .inr (.inl _) => r
  | .inr (.inr (_,z)) => r - (z.val+1)

private def fanParent {I E : Type} (ι : E → I) (r : ℕ) : FanV I E r → FanV I E r
  | .inl _ | .inr (.inl _) => .inl ()
  | .inr (.inr (e,z)) => fanpos ι r e z.castSucc

private lemma remaining_pos {I E : Type} (ι : E → I) (r : ℕ) (e : E) (z : Fin (r+1)) :
    remaining r (fanpos ι r e z) = r - z.val := by
  cases z using Fin.cases <;> simp [fanpos, remaining]

private lemma remaining_parent {I E : Type} (ι : E → I) (r : ℕ) (a : FanV I E r)
    (ha : a ≠ .inl ()) : remaining r (fanParent ι r a) = remaining r a + 1 := by
  rcases a with ⟨⟩ | (i|⟨e,z⟩)
  · exact (ha rfl).elim
  · rfl
  · change remaining r (fanpos ι r e z.castSucc) = r - (z.val+1) + 1
    rw [remaining_pos, Fin.val_castSucc]
    have := z.isLt
    omega

private lemma viable_avoid {x : V} {H n : ℕ} (hv : viable G Y U H n x) : x ∉ U := by
  cases n <;> exact hv.1

end EndFanProof

open EndFanProof in
/-- After skipping `j-(r+1)` levels, embed the hook, the principal children,
and their private tails. Remaining height zero forces the tip into `Y`,
including when that tip is the principal itself. -/
theorem endFan : E571.EndFanStatement := by
  classical
  intro I E _ _ ι r j hj
  let H := Fintype.card (FanV I E r)
  refine ⟨j * H, ?_⟩
  intro V _ G _ D x Y U S hD hS hbig
  have hx := (count_viable (G := G) (Y := Y) (U := U) H hD j x S hS).2 hbig
  obtain ⟨w,hw⟩ := descend hj hx
  let root : FanV I E r := .inl ()
  obtain ⟨g,hv,he⟩ := embed_tree (G := G) (Y := Y) (U := U) root (fanParent ι r)
    (remaining r) (remaining_parent ι r) w hw
  refine ⟨g, fun a ↦ viable_avoid (hv a), ?_, ?_, ?_⟩
  · intro i
    exact he (.inr (.inl i)) (by simp [root])
  · intro e z
    exact he (.inr (.inr (e,z))) (by simp [root])
  · intro e
    have h := hv (fanpos ι r e (Fin.last r))
    simp only [remaining_pos, Fin.val_last, Nat.sub_self] at h
    exact h.2

end
end E571
