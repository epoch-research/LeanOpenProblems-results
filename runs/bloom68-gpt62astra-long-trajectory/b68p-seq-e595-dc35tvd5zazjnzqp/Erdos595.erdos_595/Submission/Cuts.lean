import Submission.Stage

/-!
# Cuts from a spare tag

A packet with a failing pair at its assigned key also has a failing pair at
one common spare tag. The cuts use only witnesses at that spare tag.
-/

namespace Erdos595.Construction

universe u

variable {I : Type u} [LinearOrder I] {B : Base I} {U : Arena B} {j : I}
  (F : Past U j) (h : Hist B → I → ℕ)

/-- Choose injective packet keys and cuts separating the two blocks of any
live history that has a failing pair at its packet's key. -/
theorem choose_keys
    (compat : ∀ i k (_hik : i < k) (hkj : k < j) (w z : Hist B),
      live F w → live F z → record F w = record F z → w.2 j = z.2 j →
      B.p k w.1 = B.q k z.1 → (F k hkj).h w i = h w i → (F k hkj).h w i = h z k → False) :
    ∃ (key : B.P j → Tag B.P) (cut : (k : I) → Matrix I → I → Set (B.P k)),
      Function.Injective key ∧ ∀ (w : Hist B), live F w → w.2 j = key (B.p j w.1) →
        ∀ i k (_hik : i < k) (hkj : k < j), (F k hkj).h w i = h w i →
          (F k hkj).h w i = h w k → ∃ (b : I) (d : Matrix I) (a : I),
            B.p b w.1 ∈ cut b d a ∧ B.q b w.1 ∉ cut b d a := by
  let fails (w : Hist B) (i k : I) : Prop :=
    i < k ∧ ∃ hk : k < j, (F k hk).h w i = h w i ∧ (F k hk).h w i = h w k
  let bad (r : Tag B.P) (t : B.P j) : Prop :=
    ∃ w : Hist B, B.p j w.1 = t ∧ w.2 j = r ∧ live F w ∧ ∃ i k, fails w i k
  obtain ⟨key, spare, hinj, atSpare⟩ := key_match B.P j bad
  let cut (k : I) (d : Matrix I) (i : I) : Set (B.P k) :=
    (fun w : Hist B => B.p k w.1) ''
      {w | live F w ∧ w.2 j = spare ∧ record F w = d ∧ fails w i k}
  refine ⟨key, cut, hinj, ?_⟩
  intro w hw hkey i k hik hkj hi hk
  have hbad : bad (key (B.p j w.1)) (B.p j w.1) := ⟨w, rfl, hkey, hw, i, k, hik, hkj, hi, hk⟩
  obtain ⟨z, hpkt, htag, hz, a, b, hab, hbj, hza, hzb⟩ := atSpare _ hbad
  obtain ⟨hp, hq⟩ := B.res hbj hpkt
  refine ⟨b, record F z, a, ⟨z, ⟨hz, htag, rfl, hab, hbj, hza, hzb⟩, hp⟩, ?_⟩
  -- A witness on the q-side would fail at the same tag, record and pair as z.
  rintro ⟨v, ⟨hv, hvtag, hrec, _, _, hva, _⟩, he⟩
  have same : (F b hbj).h v a = (F b hbj).h z a := by
    simpa only [record_of_lt F hbj] using congrFun (congrFun hrec a) b
  exact compat a b hab hbj v z hv hz hrec (hvtag.trans htag.symm) (he.trans hq.symm)
    hva (same.trans hzb)

end Erdos595.Construction
