import FormalConjecturesUtil

/-! # Two descents per alternating orbit of a bipartite edge permutation -/

namespace Erdos184.BipCount

variable {E A B I : Type*} [Fintype E] [LinearOrder A] [LinearOrder B]

/-- Number of descent transitions in a directed bipartite trail system.
A red edge (`R e = true`) points from `a e` to `b e`. -/
def W (a : E → A) (b : E → B) (R : E → Bool) (p : Equiv.Perm E) : ℕ :=
  (Finset.univ.filter (fun e => if R e then a (p e) < a e else b (p e) < b e)).card

private theorem hit_descent {J : Type*} [LinearOrder J] (R : E → Bool) (p : Equiv.Perm E)
    (hflip : ∀ e, R (p e) = !(R e)) (g : E → I) (hg : Function.Surjective g)
    (hi : ∀ e, g (p e) = g e) (c : Bool) (x : E → J)
    (hc : ∀ e, R e = c → x (p (p e)) = x (p e))
    (hn : ∀ e, R e = c → x (p e) ≠ x e) (i : I) :
    ∃ e, g e = i ∧ R e = c ∧ x (p e) < x e := by
  classical
  let t := Finset.univ.filter (fun e => g e = i ∧ R e = c)
  have hne : t.Nonempty := by
    obtain ⟨e,he⟩ := hg i
    by_cases h : R e = c
    · exact ⟨e, by simp [t,he,h]⟩
    · have hpc : R (p e) = c := by
        rw [hflip]
        cases hr : R e <;> cases c <;> simp_all
      exact ⟨p e, by simp [t,hi e,he,hpc]⟩
  obtain ⟨e,he,hm⟩ := t.exists_max_image x hne
  obtain ⟨hgi,hri⟩ := (Finset.mem_filter.mp he).2
  have hpp : p (p e) ∈ t := by simp [t,hi,hgi,hflip,hri]
  exact ⟨e,hgi,hri,lt_of_le_of_ne (hc e hri ▸ hm _ hpp) (hn e hri)⟩

/-- Every nonempty invariant part of an alternating trail system contains both a
red descent in the `A` coordinate and a blue descent in the `B` coordinate. -/
theorem twice_card_le_W [Fintype I] (a : E → A) (b : E → B)
    (hij : Function.Injective (fun e => (a e, b e))) (R : E → Bool) (p : Equiv.Perm E)
    (hflip : ∀ e, R (p e) = !(R e))
    (hinc : ∀ e, if R e then b (p e) = b e else a (p e) = a e)
    (g : E → I) (hg : Function.Surjective g) (hi : ∀ e, g (p e) = g e) :
    2 * Fintype.card I ≤ W a b R p := by
  classical
  have hne : ∀ e, p e ≠ e := by
    intro e he
    cases h : R e <;> simpa [he,h] using hflip e
  have hrn (e : E) (he : R e = true) : a (p e) ≠ a e := by
    intro h
    exact hne e (hij (Prod.ext h (by simpa [he] using hinc e)))
  have hbn (e : E) (he : R e = false) : b (p e) ≠ b e := by
    intro h
    exact hne e (hij (Prod.ext (by simpa [he] using hinc e) h))
  have hrc (e : E) (he : R e = true) : a (p (p e)) = a (p e) := by
    simpa [hflip e,he] using hinc (p e)
  have hbc (e : E) (he : R e = false) : b (p (p e)) = b (p e) := by
    simpa [hflip e,he] using hinc (p e)
  let d := Finset.univ.filter (fun e => if R e then a (p e) < a e else b (p e) < b e)
  have surj : Function.Surjective (fun e : d => (R e.val,g e.val)) := by
    rintro ⟨c,i⟩
    cases c
    · obtain ⟨e,hg',hr,hd⟩ := hit_descent R p hflip g hg hi false b hbc hbn i
      exact ⟨⟨e,by simp [d,hr,hd]⟩, Prod.ext hr hg'⟩
    · obtain ⟨e,hg',hr,hd⟩ := hit_descent R p hflip g hg hi true a hrc hrn i
      exact ⟨⟨e,by simp [d,hr,hd]⟩, Prod.ext hr hg'⟩
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, W, d]
    using Fintype.card_le_of_surjective _ surj

end Erdos184.BipCount
