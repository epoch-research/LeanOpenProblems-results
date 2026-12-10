import Submission.TreeCode

/-! # Padding the tree weights with a binary packet -/

namespace Erdos1Code

/-- The integer represented by the selected packet bits, before scaling by `Q h`. -/
private def packet {k : ℕ} (t : Finset (Fin k)) : ℤ :=
  ↑(∑ j ∈ t.map Fin.valEmbedding, (2 : ℕ) ^ j)

private theorem packet_bounds {k : ℕ} (t : Finset (Fin k)) :
    0 ≤ packet t ∧ packet t < (2 : ℤ) ^ k := by
  have hlt : ∑ j ∈ t.map Fin.valEmbedding, (2 : ℕ) ^ j < 2 ^ k := by
    apply Nat.geomSum_lt le_rfl
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact i.isLt
  unfold packet
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast hlt⟩

private theorem packet_injective (k : ℕ) : Function.Injective (packet (k := k)) := by
  intro s t h
  apply Finset.map_injective Fin.valEmbedding
  exact Finset.geomSum_injective (n := 2) le_rfl (Int.natCast_inj.mp h)

/-- After applying the carry rule, `u` and `v` are the remainders modulo `R`
    in the resulting equality `R * c + u = R * d + v`. -/
private theorem unpad {R q a b c d u v : ℤ} (hR : 0 < R) (hq : 0 < q)
    (hu : 0 ≤ u ∧ u < R) (hv : 0 ≤ v ∧ v < R)
    (carry : q ∣ b - a → b - a = q * (d - c))
    (hsum : c * ((R - 1) * q) + a + q * u = d * ((R - 1) * q) + b + q * v) :
    a = b ∧ u = v := by
  have hdvd : q ∣ b - a := ⟨(c - d) * (R - 1) + u - v, by linear_combination -hsum⟩
  have hdiff := carry hdvd
  have hpacked : R * c + u = R * d + v := by
    apply mul_left_cancel₀ hq.ne'
    linear_combination hsum + hdiff
  have huv : u = v := by
    simpa only [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hu.1 hu.2,
      Int.emod_eq_of_lt hv.1 hv.2] using congrArg (· % R) hpacked
  rw [huv] at hpacked
  have hcd : c = d := mul_left_cancel₀ hR.ne' (add_right_cancel hpacked)
  rw [hcd, sub_self, mul_zero] at hdiff
  exact ⟨(sub_eq_zero.mp hdiff).symm, huv⟩

private def padWeight {h : ℕ} (k : ℕ) (w : Fin (dim h) → ℤ) : Fin (dim h) ⊕ Fin k → ℤ
  | .inl i => ((2 : ℤ) ^ k - 1) * Q h + w i
  | .inr j => Q h * (2 : ℤ) ^ (j : ℕ)

private theorem padWeight_sum_injective {h k : ℕ} {w : Fin (dim h) → ℤ}
    {E : Finset (Fin (dim h)) → Word h} (he : Function.Injective E)
    (hr : ∀ S, raw h (E S) = ∑ i ∈ S, w i) (hc : ∀ S, count h (E S) = (S.card : ℤ))
    (hi : ∀ x y : Word h, B h ∣ raw h y - raw h x → x = y)
    (hf : ∀ x y : Word h, Q h ∣ raw h y - raw h x →
      raw h y - raw h x = Q h * (count h y - count h x)) :
    Function.Injective (fun S : Finset (Fin (dim h) ⊕ Fin k) => S.sum (padWeight k w)) := by
  have formula (S : Finset (Fin (dim h) ⊕ Fin k)) :
      S.sum (padWeight k w) = count h (E S.toLeft) * (((2 : ℤ) ^ k - 1) * Q h) +
        raw h (E S.toLeft) + Q h * packet S.toRight := by
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, hc, hr]
    simp [padWeight, packet, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_map]
  intro S T hST
  obtain ⟨hraw, hpacket⟩ := unpad (by positivity) (Q_pos h)
    (packet_bounds S.toRight) (packet_bounds T.toRight) (hf (E S.toLeft) (E T.toLeft))
    ((formula S).symm.trans (hST.trans (formula T)))
  have hleft : S.toLeft = T.toLeft := he <| hi _ _ (by simp [hraw])
  have hright : S.toRight = T.toRight := packet_injective k hpacket
  calc
    S = S.toLeft.disjSum S.toRight := Finset.toLeft_disjSum_toRight.symm
    _ = T.toLeft.disjSum T.toRight := by rw [hleft, hright]
    _ = T := Finset.toLeft_disjSum_toRight

/-- Realize positive indexed weights by a finset of naturals. Injectivity on singletons
    gives an embedding, and every subset of its image is the image of an index subset. -/
private theorem weight_finset {ι : Type*} [Fintype ι] {M : ℤ} (z : ι → ℤ)
    (hz : ∀ i, 0 < z i ∧ z i ≤ M)
    (hsum : Function.Injective (fun S : Finset ι => S.sum z)) :
    ∃ A : Finset ℕ, A.card = Fintype.card ι ∧ A ⊆ Finset.Icc 1 M.toNat ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  let f (i : ι) := (z i).toNat
  have hcast (i : ι) : (f i : ℤ) = z i := Int.toNat_of_nonneg (hz i).1.le
  have hsum' : Function.Injective (fun S : Finset ι => S.sum f) := by
    intro S T hST
    apply hsum
    simpa only [Nat.cast_sum, hcast] using congrArg (fun n : ℕ => (n : ℤ)) hST
  have hf : Function.Injective f := by
    intro i j hij
    apply Finset.singleton_inj.mp
    apply hsum'
    simpa only [Finset.sum_singleton] using hij
  let e : ι ↪ ℕ := ⟨f, hf⟩
  refine ⟨Finset.univ.map e, by simp, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
    apply Finset.mem_Icc.mpr
    change 1 ≤ (z i).toNat ∧ (z i).toNat ≤ M.toNat
    exact ⟨Int.lt_toNat.mpr (hz i).1, Int.toNat_le_toNat (hz i).2⟩
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ hST
    change S.sum id = T.sum id at hST
    obtain ⟨U, _, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨V, _, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hT)
    have hUV : U = V := hsum' (by simpa [Finset.sum_map, e] using hST)
    exact Subtype.ext (congrArg (Finset.map e) hUV)

theorem padded_family (h k : ℕ) (w : Fin (dim h) → ℤ) (E : Finset (Fin (dim h)) → Word h)
    (hw : ∀ i, 0 < w i ∧ w i ≤ B h) (he : Function.Injective E)
    (hr : ∀ S, raw h (E S) = ∑ i ∈ S, w i) (hc : ∀ S, count h (E S) = (S.card : ℤ))
    (hi : ∀ x y : Word h, B h ∣ raw h y - raw h x → x = y)
    (hf : ∀ x y : Word h, Q h ∣ raw h y - raw h x →
      raw h y - raw h x = Q h * (count h y - count h x)) :
    ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ A.card = dim h + k ∧
      (N : ℤ) ≤ (2 : ℤ) ^ k * Q h + B h ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  let R : ℤ := 2 ^ k
  let M := R * Q h + B h
  have hR : 0 < R := pow_pos (by decide) k
  have hq := Q_pos h
  have hB := B_pos h
  have hM : 0 < M := add_pos (mul_pos hR hq) hB
  have bounds (i : Fin (dim h) ⊕ Fin k) : 0 < padWeight k w i ∧ padWeight k w i ≤ M := by
    rcases i with i | j
    · change 0 < (R - 1) * Q h + w i ∧ (R - 1) * Q h + w i ≤ R * Q h + B h
      exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (by omega) hq.le) (hw i).1,
        add_le_add (mul_le_mul_of_nonneg_right (by omega) hq.le) (hw i).2⟩
    · have hp : (2 : ℤ) ^ (j : ℕ) ≤ R := pow_le_pow_right₀ (by decide) j.isLt.le
      refine ⟨mul_pos hq (by positivity), ?_⟩
      calc
        Q h * (2 : ℤ) ^ (j : ℕ) ≤ Q h * R := mul_le_mul_of_nonneg_left hp hq.le
        _ = R * Q h := mul_comm _ _
        _ ≤ R * Q h + B h := le_add_of_nonneg_right hB.le
  obtain ⟨A, hcard, hsub, hinj⟩ :=
    weight_finset (padWeight k w) bounds (padWeight_sum_injective he hr hc hi hf)
  exact ⟨M.toNat, A, by omega, by simpa using hcard, (Int.toNat_of_nonneg hM.le).le, hsub, hinj⟩

end Erdos1Code
