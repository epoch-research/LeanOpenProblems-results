import Submission.Shapes

/-!
# A polynomial alphabet for one coarse coordinate of an AP

Anchor the intercept at the time with least fractional part. Both the forward and
backward floor-slope profiles can be snapped to ratios of bounded integers.
No real-plane cell decomposition or number-theoretic approximation is needed.
-/
namespace AP138
namespace Words

private abbrev Bnd (k R : ℕ) := (k+1)*(R+1)+1

/-- The integer parts of `j*b` for all `1≤j≤k` have a joint rational witness. -/
private theorem snap (k R : ℕ) (hk : 1 ≤ k) (b : ℚ) (hb : 0 ≤ b) (hbR : b ≤ R) :
    ∃ (n d : Fin (Bnd k R)), ∀ s : ℕ, s ≤ k →
      ⌊(s:ℚ)*b⌋ = ⌊(s:ℚ)*((n.val:ℚ)/d.val)⌋ := by
  classical
  let T := Finset.Icc 1 k
  let slope : ℕ → ℚ := fun i ↦ (⌊(i:ℚ)*b⌋ : ℤ) / (i:ℚ)
  obtain ⟨d, hd, hmax⟩ := T.exists_max_image slope ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,hk⟩⟩
  obtain ⟨hd1,hdk⟩ := Finset.mem_Icc.mp hd
  have hdpos : (0:ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdT : d < Bnd k R := by dsimp [Bnd]; nlinarith
  let l : ℤ := ⌊(d:ℚ)*b⌋
  have hl0 : 0 ≤ l := Int.floor_nonneg.mpr (mul_nonneg (by positivity) hb)
  have hl : l ≤ (k:ℤ)*R := by
    have hh : (d:ℚ)*b ≤ (k:ℚ)*R := mul_le_mul (by exact_mod_cast hdk) hbR hb (by positivity)
    have hle := (Int.floor_le ((d:ℚ)*b)).trans hh
    exact_mod_cast hle
  have hn : l.toNat < Bnd k R := by
    have : l.toNat ≤ k*R := by exact_mod_cast (show (l.toNat:ℤ) ≤ (k:ℤ)*R by simpa [Int.toNat_of_nonneg hl0] using hl)
    dsimp [Bnd]; nlinarith
  refine ⟨⟨l.toNat,hn⟩,⟨d,hdT⟩,?_⟩
  intro s hs
  change ⌊(s:ℚ)*b⌋ = ⌊(s:ℚ)*((l.toNat:ℚ)/d)⌋
  have hlq : (l.toNat:ℚ)=(l:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hl0
  rw [hlq]
  by_cases hzero : s=0
  · simp [hzero]
  have hspos : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
  have hmax' := hmax s (Finset.mem_Icc.mpr ⟨by omega,hs⟩)
  change (⌊(s:ℚ)*b⌋:ℚ)/(s:ℚ) ≤ (l:ℚ)/(d:ℚ) at hmax'
  have upper : (l:ℚ)/d ≤ b := (div_le_iff₀ hdpos).mpr (by simpa [l,mul_comm] using Int.floor_le ((d:ℚ)*b))
  apply le_antisymm
  · exact Int.le_floor.mpr (by simpa [mul_comm] using (div_le_iff₀ hspos).mp hmax')
  · exact Int.floor_le_floor (mul_le_mul_of_nonneg_left upper (le_of_lt hspos))

/-- Shift to a minimum fractional part: no wrap subtracting the anchor. -/
private theorem anchor (k : ℕ) (hk : 0 < k) (a b : ℚ) :
    ∃ j : Fin k, ∀ t : Fin k, ⌊a+(t.val:ℚ)*b⌋ =
      ⌊a+(j.val:ℚ)*b⌋ + ⌊((t.val:ℚ)-(j.val:ℚ))*b⌋ := by
  classical
  let v (t : Fin k) : ℚ := a+(t.val:ℚ)*b
  let f (t : Fin k) : ℚ := v t - ⌊v t⌋
  obtain ⟨j,-,hj⟩ := Finset.univ.exists_min_image f ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  refine ⟨j, fun t ↦ ?_⟩
  have lo := hj t (Finset.mem_univ _)
  have hi := Int.lt_floor_add_one (v t)
  have low := Int.floor_le (v j)
  have eq : ⌊((t.val:ℚ)-(j.val:ℚ))*b⌋ = ⌊v t⌋ - ⌊v j⌋ := by
    apply Int.floor_eq_iff.mpr
    change v j - (⌊v j⌋:ℚ) ≤ v t - (⌊v t⌋:ℚ) at lo
    rw [Int.cast_sub]
    have sub : ((t.val:ℚ)-(j.val:ℚ))*b = v t - v j := by dsimp [v]; ring
    rw [sub]
    constructor <;> linarith
  rw [eq]; change ⌊v t⌋ = ⌊v j⌋ + (⌊v t⌋-⌊v j⌋); omega

private noncomputable def decode {k R : ℕ} (c : Fin 6 → Fin (Bnd k R)) (t : Fin k) : ℤ :=
  if (c 0).val ≤ t.val then
    ((c 1).val:ℤ) + ⌊((t.val-(c 0).val:ℕ):ℚ)* ((c 2).val:ℚ)/(c 3).val⌋
  else
    ((c 1).val:ℤ) + (⌊(((c 0).val-t.val:ℕ):ℚ) * ((c 4).val:ℚ)/(c 5).val⌋ -
      ((((c 0).val-t.val)*R:ℕ):ℤ))

private theorem patterns (k R : ℕ) (hk : 1 ≤ k) (a b : ℚ)
    (ha : 0 ≤ a) (haR : a < R) (hb : 0 ≤ b) (hbR : b ≤ R) :
    ∃ c : Fin 6 → Fin (Bnd k R), ∀ t : Fin k, ⌊a+(t.val:ℚ)*b⌋ = decode c t := by
  classical
  obtain ⟨j,hj⟩ := anchor k (by omega) a b
  obtain ⟨n,d,hd⟩ := snap k R hk b hb hbR
  obtain ⟨p,q,hq⟩ := snap k R hk ((R:ℚ)-b) (by linarith) (by linarith)
  let e : ℤ := ⌊a+(j.val:ℚ)*b⌋
  have he0 : 0 ≤ e := Int.floor_nonneg.mpr (by positivity)
  have hJ : j.val < Bnd k R := by dsimp [Bnd]; have := j.isLt; nlinarith
  have he : e.toNat < Bnd k R := by
    have hh : (j.val:ℚ)*b ≤ (k:ℚ)*R := mul_le_mul (by exact_mod_cast le_of_lt j.isLt) hbR hb (by positivity)
    have hlt : e < (R:ℤ)+(k:ℤ)*R := by apply Int.floor_lt.mpr; push_cast; linarith
    have ht : e.toNat < R+k*R := by exact_mod_cast (show (e.toNat:ℤ)<(R:ℤ)+k*R by simpa [Int.toNat_of_nonneg he0] using hlt)
    dsimp [Bnd]; nlinarith
  refine ⟨![⟨j.val,hJ⟩,⟨e.toNat,he⟩,n,d,p,q],?_⟩
  intro t
  rw [hj t]
  change e + _ = _
  by_cases h : j.val ≤ t.val
  · simp [decode,h,Int.toNat_of_nonneg he0]
    have := hd (t.val-j.val) (by have := t.isLt; omega)
    rw [Nat.cast_sub h] at this
    simpa [Nat.cast_sub h,mul_div_assoc] using this
  · have ht : t.val ≤ j.val := by omega
    simp [decode,h,Int.toNat_of_nonneg he0]
    let s := j.val-t.val
    have hsub : ((t.val:ℚ)-(j.val:ℚ))*b = (s:ℚ)*((R:ℚ)-b)-(s*R:ℕ) := by
      dsimp [s]; rw [Nat.cast_mul,Nat.cast_sub ht]; ring
    rw [hsub,Int.floor_sub_natCast, hq s (by dsimp [s]; have := j.isLt; omega)]
    simp [s,mul_div_assoc]

/-- Ordinary division on one digit row, after reducing the start and slope. -/
private theorem digit_normal (k R U a d i : ℕ) [NeZero R] (hU : 0 < U) :
    ∃ x y : ℚ, 0 ≤ x ∧ x < R ∧ 0 ≤ y ∧ y ≤ R ∧ ∀ t : Fin k,
      dig (R*U) (a+t.val*d) i / U % R = ⌊x+(t.val:ℚ)*y⌋.toNat % R := by
  let D := (R*U)^i * U
  have hD : 0<D := by dsimp [D]; have := NeZero.pos R; positivity
  let A := a % (D*R)
  let B := d % (D*R)
  have hA : A<D*R := Nat.mod_lt _ (Nat.mul_pos hD (NeZero.pos R))
  have hB : B<D*R := Nat.mod_lt _ (Nat.mul_pos hD (NeZero.pos R))
  have hDQ : (0:ℚ)<D := by exact_mod_cast hD
  refine ⟨(A:ℚ)/D,(B:ℚ)/D,by positivity,(div_lt_iff₀ hDQ).mpr ?_,by positivity,
    le_of_lt ((div_lt_iff₀ hDQ).mpr ?_),?_⟩
  · exact_mod_cast (by simpa [Nat.mul_comm] using hA : A < R*D)
  · exact_mod_cast (by simpa [Nat.mul_comm] using hB : B < R*D)
  · intro t
    have heq : (A+t.val*B) % (D*R) = (a+t.val*d) % (D*R) :=
      (Nat.mod_modEq a (D*R)).add ((Nat.mod_modEq d (D*R)).mul_left t.val)
    have hdiv := congrArg (fun n : ℕ ↦ n / D) heq
    simp only [Nat.mod_mul_right_div_self] at hdiv
    have hs : (A:ℚ)/D+(t.val:ℚ)*((B:ℚ)/D) = ((A+t.val*B:ℕ):ℚ)/D := by push_cast; ring
    rw [hs,Int.floor_toNat,Nat.floor_div_eq_div]
    simp only [dig,Nat.mod_mul_left_div_self,Nat.mod_mod,Nat.div_div_eq_div_mul]
    exact hdiv.symm

end Words

/-- A small common family of coarse tag words for all starts and steps. -/
theorem coarse_family (k R U m : ℕ) [NeZero R] (hk : 2 ≤ k) (hU : 0 < U) :
    ∃ F : Finset (Fin k → Fin m → Fin R),
      F.card ≤ (((k+1)*(R+1)+1)^6)^m ∧ ∀ a d, tagWord k R U m a d ∈ F := by
  classical
  let T := (k+1)*(R+1)+1
  let decode (c : Fin m → Fin 6 → Fin T) : Fin k → Fin m → Fin R := fun j i ↦
    ⟨(Words.decode (c i) j).toNat % R, Nat.mod_lt _ (NeZero.pos R)⟩
  refine ⟨Finset.univ.image decode,?_,?_⟩
  · simpa [T,Fintype.card_fun] using (Finset.card_image_le (s:=Finset.univ) (f:=decode))
  · intro a d
    have coord (i : Fin m) : ∃ c : Fin 6 → Fin T, ∀ j : Fin k,
        (tagWord k R U m a d j i).val = (Words.decode c j).toNat % R := by
      obtain ⟨x,y,hx,hxR,hy,hyR,H⟩ := Words.digit_normal k R U a d i.val hU
      obtain ⟨c,hc⟩ := Words.patterns k R (by omega) x y hx hxR hy hyR
      exact ⟨c,fun j ↦ (H j).trans (by rw [hc j])⟩
    choose c hc using coord
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _, funext fun j ↦ funext fun i ↦ Fin.ext (hc i j).symm⟩

end AP138
