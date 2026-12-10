import Submission.Upper.IntervalCaps
import Submission.Upper.IntervalRead

/-! # A spanning exposure for the actual frozen roles

Propagate from the two cut ends **outwards** to every hub on the corresponding
side, then along every outside branch. Only the credited near vertex, the
borrowed far hub, or the independent far hub of a miss may start its cap. -/

namespace Erdos571.Hub.Interval
open Finset SimpleGraph Batch
variable {h k : ℕ} (B : Interval h) {a : Hubs h → ℕ} (hk : 2 ≤ k)

private theorem by_position (l : Link a) {j : ℕ} (hj : j ≤ k) (hk : 0 < k) (P : Role a k → Prop)
    (zero : j = 0 → P (hub (src l))) (end_ : j = k → P (dst l)) (interior : ∀ b, P (mid l b)) : P (atPos l j) := by
  by_cases h0 : j = 0; · subst j; simpa using zero rfl
  by_cases he : j = k; · subst j; simpa [atPos_end _ hk] using end_ rfl
  let b : Fin (k-1) := ⟨j-1,by omega⟩
  have hidx : b.val+1 = j := by dsimp [b]; omega
  rw [← hidx,atPos_mid]; exact interior b

section Propagate
variable {U : Set (Role a k)} {S : Finset (Role a k)}
variable (close : ∀ x ∈ U, ∀ y ∈ S, (template a k).Adj x y → y ∈ U)

include close

private theorem ascend (l : Link a) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) (hi : atPos l i ∈ U)
    (good : ∀ n, i < n → n ≤ j → atPos l n ∈ S) : atPos l j ∈ U := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ n hn ih =>
    exact close _ (ih (by omega) (fun m hm hmn ↦ good m hm (by omega))) _
      (good _ (by omega) le_rfl) (step_adj _ (by omega))

private theorem descend (l : Link a) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) (hi : atPos l j ∈ U)
    (good : ∀ n, i ≤ n → n < j → atPos l n ∈ S) : atPos l i ∈ U := by
  exact Nat.decreasingInduction' (P:=fun v ↦ atPos l v ∈ U)
    (fun n hn hin known ↦ close _ known _ (good n hin hn) (step_adj _ (by omega)).symm) hij hi
end Propagate

theorem grows_frozen : Forest.Grows (template a k) (B.seeds hk) (B.frozen hk) := by
  intro U seedPin close
  have root {x : Role a k} (hr : x ∈ B.roots hk) : x ∈ U := seedPin (B.roots_subset_seeds hk hr)
  have lcap {x : Role a k} (hx : x ∈ B.leftCap) : x ∈ B.frozen hk := (B.mem_frozen hk).mpr (Or.inr (Or.inl hx))
  have rcap {x : Role a k} (hx : x ∈ B.rightCap) : x ∈ B.frozen hk := (B.mem_frozen hk).mpr (Or.inr (Or.inr hx))
  have leftPos (e : Fin h) (hl : e.castSucc < B.l) {n : ℕ} (hn : n < k) :
      atPos (.inl e) n ∈ B.frozen (a:=a) hk :=
    by_position _ hn.le (by omega) _ (fun _ ↦ lcap hl) (by omega) (fun _ ↦ lcap hl)
  have rightPos (e : Fin h) (hr : B.r < e.succ) (hm : B.r < e.castSucc ∨ B.r = e.castSucc ∧ ¬B.both)
      {n : ℕ} (hn : 0 < n) (hkn : n ≤ k) : atPos (.inl e) n ∈ B.frozen (a:=a) hk :=
    by_position _ hkn (by omega) _ (by omega) (fun _ ↦ rcap hr) (fun _ ↦ rcap hm)
  have leftHub (i : Hubs h) : i < B.l → hub (a:=a) (k:=k) i ∈ U := by
    induction i using Fin.reverseInduction with
    | last => intro hl; exact False.elim ((Fin.le_last _).not_gt hl)
    | cast e ih =>
      intro hl
      have down {n : ℕ} (hn : n ≤ k) (know : atPos (.inl e) n ∈ U) : hub e.castSucc ∈ U := by
        simpa [src] using descend close (.inl e) (Nat.zero_le n) hn know (fun _ _ hj ↦ leftPos e hl (hj.trans_le hn))
      by_cases eq : e.succ = B.l
      · have p : B.left := by rw [left,← eq]; exact Nat.succ_pos _
        have he : B.leftEdge p = e := Fin.succ_injective _ ((B.succ_leftEdge p).trans eq.symm)
        have known := root (B.leftNear_root (a:=a) hk p); rw [B.leftNear_pos hk,he] at known
        exact down (Nat.sub_le ..) known
      · have h' : e.succ < B.l := lt_of_le_of_ne (show e.succ.val ≤ B.l.val from hl) eq
        exact down le_rfl (by simpa [atPos_end _ (by omega : 0 < k),dst] using ih h')
  have rightHub (i : Hubs h) : B.r < i → hub (a:=a) (k:=k) i ∈ U := by
    induction i using Fin.induction with
    | zero => intro hr; exact False.elim ((Fin.zero_le _).not_gt hr)
    | succ e ih =>
      intro hr
      have up {n : ℕ} (hn : n ≤ k) (hm : B.r < e.castSucc ∨ B.r = e.castSucc ∧ ¬B.both)
          (know : atPos (.inl e) n ∈ U) : hub e.succ ∈ U := by
        simpa [atPos_end _ (by omega : 0 < k),dst] using
          ascend close (.inl e) hn le_rfl know (fun _ hgt hle ↦ rightPos e hr hm (by omega) hle)
      by_cases eq : B.r = e.castSucc
      · have p : B.right := by rw [right,eq]; exact e.isLt
        have he : B.rightEdge p = e := Fin.ext (show B.r.val = e.castSucc.val from congrArg Fin.val eq)
        by_cases dbl : B.both
        · by_cases miss : a B.r = 0
          · apply seedPin; change hub e.succ ∈ B.seeds hk; rw [seeds,dif_pos (show B.miss a from ⟨dbl,miss⟩),he]; exact mem_insert_self ..
          · exact he ▸ root (B.borrowed_root (k:=k) hk ⟨dbl,Nat.pos_of_ne_zero miss⟩)
        · have known := root (B.rightNear_root (a:=a) hk p dbl); rw [B.rightNear_pos hk,he] at known
          exact up (by omega) (Or.inr ⟨eq,dbl⟩) known
      · have h' : B.r < e.castSucc := lt_of_le_of_ne (show B.r.val ≤ e.castSucc.val from Nat.le_of_lt_succ hr) eq
        exact up (Nat.zero_le _) (Or.inl h') (by simpa [src] using ih h')
  have branch (t : Term a) (hout : t.1 < B.l ∨ B.r < t.1) {j : ℕ} (hj : j ≤ k) : atPos (.inr t) j ∈ U := by
    apply ascend close _ (Nat.zero_le _) hj
    · rw [atPos_zero]; exact hout.elim (leftHub _) (rightHub _)
    · intro n _ hn
      apply by_position _ (hn.trans hj) (by omega)
      · exact fun _ ↦ hout.elim (fun hl ↦ lcap hl) (fun hr ↦ rcap hr)
      · exact fun _ ↦ hout.elim (fun hl ↦ lcap hl) (fun hr ↦ rcap hr)
      · exact fun _ ↦ hout.elim (fun hl ↦ lcap hl) (fun hr ↦ rcap hr)
  intro x hx; rcases (B.mem_frozen hk).mp hx with hr|hc; exact root hr
  rcases x with (i|t) | i | ⟨e|t,j⟩
  · exact close _ (hc.elim (leftHub _) (rightHub _)) _ hx (short_adj i)
  · simpa [atPos_end _ (by omega : 0 < k),dst] using branch t hc (j:=k) le_rfl
  · exact hc.elim (leftHub _) (rightHub _)
  · change mid (.inl e) j ∈ U; rw [← atPos_mid]; rcases hc with hl|hr
    · exact ascend close _ (Nat.zero_le _) (by omega) (by simpa [src] using leftHub e.castSucc hl)
        (fun _ _ hn ↦ leftPos e hl (by omega))
    · have hg : B.r < e.succ := lt_of_le_of_lt (hr.elim le_of_lt (fun q ↦ q.1.le)) Fin.castSucc_lt_succ
      exact descend close _ (by omega : j.val+1 ≤ k) le_rfl
        (by simpa [atPos_end _ (by omega : 0 < k),dst] using rightHub e.succ hg)
        (fun _ hn hk' ↦ rightPos e hg hr (by omega) hk'.le)
  · change mid (.inr t) j ∈ U; rw [← atPos_mid]; exact branch t hc (by omega)

/-- In the extension phase *all* hubs have known names (inside: batch;
outside: caps), so every remaining original coordinate can be read along a
physical edge. This includes the original arms discarded by the credits. -/
theorem grows_all : Forest.Grows (template a k) (B.learned hk) univ := by
  intro U know close
  have hubs (i : Hubs h) : hub (a:=a) (k:=k) i ∈ U := by
    apply know; apply mem_union_left; change hub i ∈ B.frozen hk ∪ B.roles hk
    by_cases hi : i ∈ B.inside
    · exact mem_union_right _ (B.hubs_subset_roles hk (B.hub_mem_hubs.mpr hi))
    · apply mem_union_left; apply (B.mem_frozen hk).mpr; right
      simp only [left_hub,right_hub]; by_contra! hit; exact hi (B.mem_inside.mpr ⟨hit.1,hit.2⟩)
  have pos (w : Link a) {j : ℕ} (hj : j ≤ k) : atPos w j ∈ U := ascend close _ (Nat.zero_le _) hj
    (by simpa using hubs (src w)) (fun _ _ _ ↦ mem_univ _)
  rintro ((i|t)|i|⟨w,j⟩) _
  · exact close _ (hubs i) _ (mem_univ _) (short_adj i)
  · simpa [atPos_end _ (by omega : 0 < k),dst] using pos (.inr t) (j:=k) le_rfl
  · exact hubs i
  · change mid w j ∈ U; rw [← atPos_mid]; exact pos w (by omega)

end Erdos571.Hub.Interval
