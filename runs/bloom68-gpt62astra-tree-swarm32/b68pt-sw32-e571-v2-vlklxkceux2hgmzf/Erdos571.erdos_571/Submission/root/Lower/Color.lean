import Submission.Lower.ExtensionLemmas
import Submission.Lower.ColorBasic

namespace Erdos571.Lower

private def phase (k : ℕ) (x : Bool) : Bool := if k%2 = 0 then false else x
private def alter (x : Bool) (l : ℕ) : Bool := if l%2=0 then x else !x

private theorem alter_ne_succ (x : Bool) (l : ℕ) : alter x l ≠ alter x (l+1) := by
  cases x <;> simp only [alter] <;> split_ifs <;> simp_all <;> omega

private def rawColor {r a b : ℕ} (P : Pattern r a b) (c : Fin r ⊕ Fin a → Bool) (k : ℕ) :
    ERoot r ⊕ EFree a b k → Bool
  | .inl (.inl u) => phase k (c (.inl u))
  | .inl (.inr x) => !(phase k x)
  | .inr (.inl i) => phase k (c (.inr i))
  | .inr (.inr (e,l)) => alter (phase k (c (P.src e))) (l.val+1)

private theorem raw_old {r a b : ℕ} (P : Pattern r a b) (c : Fin r ⊕ Fin a → Bool) (k : ℕ)
   (x : Fin r ⊕ Fin a) : rawColor P c k (extOld x) = phase k (c x) := by cases x <;> rfl

private theorem raw_point {r a b : ℕ} (P : Pattern r a b) (c : Fin r ⊕ Fin a → Bool) (k : ℕ)
    (hc : ∀ e, c (P.src e) ≠ c (P.dst e)) (e : Fin b) (j : Fin (k+1)) :
    rawColor P c k (extPoint P k e j) = alter (phase k (c (P.src e))) j.val := by
  by_cases h : j.val = 0
  · simp [extPoint, raw_old, alter, h]
  by_cases h' : j.val=k
  · have he := hc e
    have hk0 : k ≠ 0 := by omega
    by_cases hk : k%2=0 <;> cases h₁ : c (P.src e) <;> cases h₂ : c (P.dst e) <;>
      simp_all [extPoint, raw_old, phase, alter]
  · have h₁ : j.val - 1 + 1 = j.val := by omega
    simp [extPoint, h, h', rawColor, h₁]

/-- The old coloring extends along the paths, with both old color classes taking a
single color on a subdivision of even length. -/
noncomputable def extensionColor {r a b : ℕ} (P : Pattern r a b)
    (c : Fin r ⊕ Fin a → Bool) (k : ℕ) : Fin (r+2) ⊕ Fin (a+(k-1)*b) → Bool :=
  fun v => rawColor P c k (Sum.map (extRidx r).symm (extAidx a b k).symm v)

private theorem extensionColor_map {r a b : ℕ} (P : Pattern r a b)
    (c : Fin r ⊕ Fin a → Bool) (k : ℕ) (x : ERoot r ⊕ EFree a b k) :
    extensionColor P c k (Sum.map (extRidx r) (extAidx a b k) x) = rawColor P c k x := by
  cases x <;> simp [extensionColor]

theorem extensionColor_proper {r a b : ℕ} (P : Pattern r a b)
    (c : Fin r ⊕ Fin a → Bool) (k : ℕ) (hk : 0 < k) (hc : ∀ e, c (P.src e) ≠ c (P.dst e))
    (s : Fin (k*b + a)) : extensionColor P c k ((P.extension c k hk).src s) ≠
          extensionColor P c k ((P.extension c k hk).dst s) := by
  obtain ⟨s,rfl⟩ := (extEidx a b k).surjective s
  simp only [Pattern.extension_src, Pattern.extension_dst, extensionColor_map]
  rcases s with ⟨e,j⟩ | i
  · simpa only [extSrc,extDst,Fin.val_castSucc,Fin.val_succ,raw_point P c k hc] using alter_ne_succ (phase k (c (P.src e))) j.val
  · simp [extSrc, extDst,rawColor]

theorem extensionColor_both {r a b : ℕ} (P : Pattern r a b)
    (c : Fin r ⊕ Fin a → Bool) (k : ℕ) (hk : 0 < k) (hb : 0 < b)
    (hboth : ∀ z : Bool, ∃ u : Fin a, c (.inr u) = z) (z : Bool) :
    ∃ u : Fin (a+(k-1)*b), extensionColor P c k (.inr u) = z := by
  by_cases he : k%2 = 0
  · cases z
    · obtain ⟨u,hu⟩ := hboth false
      refine ⟨extAidx a b k (.inl u), ?_⟩
      simp [extensionColor, rawColor, phase, he]
    · let l : Fin (k-1) := ⟨0, by omega⟩
      refine ⟨extAidx a b k (.inr (⟨0,hb⟩, l)), ?_⟩
      simp [extensionColor, rawColor, phase, he, alter,l]
  · obtain ⟨u,hu⟩ := hboth z
    refine ⟨extAidx a b k (.inl u), ?_⟩
    simp [extensionColor, rawColor, phase, he, hu]

end Erdos571.Lower
