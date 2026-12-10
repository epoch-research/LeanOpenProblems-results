import Submission.Light.PLTint

namespace PP.PL

private lemma flip_two (a : ℕ) (b : Bool) : flipN (a+2) b = flipN a b := by simp [flipN]

theorem flip_mod_two (a : ℕ) (b : Bool) : flipN a b = if a%2=0 then b else !b := by
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more a ih _ => simpa [flip_two] using ih

/-- The shape of a terminal-path test. `shift` is the connector deficit; the
remaining deficit is at the far end. Reversal is chosen before pinning Q. -/
structure Alignment (j l : ℕ) (start want : Bool) where
  reverse : Bool
  shift : ℕ
  small : shift ≤ 1
  fits : j+shift ≤ l
  hub : flipN shift (if reverse then flipN j start else start) = want
  distinct : shift+1 < j-((l-j-shift)%2)

theorem align {j l : ℕ} {start want : Bool} (hj : 3≤j) (hl : j≤l)
    (allowed : j%2=0 → l=j → start=want) : Nonempty (Alignment j l start want) := by
  by_cases h : start=want
  · exact ⟨⟨false,0,by decide,by simpa using hl,by simpa using h,by omega⟩⟩
  by_cases odd : j%2=1
  · exact ⟨⟨true,0,by decide,by simpa using hl,by cases start <;> cases want <;> simp_all [flip_mod_two],by omega⟩⟩
  · have h₁ : j%2=0 := by omega
    have h₂ : l≠j := fun hl => h (allowed h₁ hl)
    exact ⟨⟨false,1,by decide,by omega,by cases start <;> cases want <;> simp_all,by omega⟩⟩

lemma Alignment.far_tint {j l : ℕ} {start want : Bool} (p : Alignment j l start want) :
    flipN (j-((l-j-p.shift)%2)) (if p.reverse then flipN j start else start)=flipN l want := by
  apply Eq.trans _ (congrArg (flipN l) p.hub)
  rw [← flipN_add]
  have hd := p.fits; have hs := p.small; have hx := p.distinct
  have : (j-((l-j-p.shift)%2))%2=(p.shift+l)%2 := by omega
  rw [flip_mod_two,flip_mod_two (p.shift+l),this]

end PP.PL
