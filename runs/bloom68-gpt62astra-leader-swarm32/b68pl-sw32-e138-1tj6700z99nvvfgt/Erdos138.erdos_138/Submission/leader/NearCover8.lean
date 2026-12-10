import Submission.Defs

/-! # A cover made from good charts and a bounded set of exceptional charts -/
namespace E138

/-- Pick one template in each of the `m` charts, with at most `b` of them
chosen from their expanded (arbitrary rather than polynomial) family. -/
theorem near_cover_charts {β : Type*} (m b A Q g e : ℕ) (hA : 0 < A) (hQ : 0 < Q)
    (G U : Fin m → Finset β) (hG : ∀ j, (G j).card ≤ Q ^ g)
    (hU : ∀ j, (U j).card ≤ A * Q ^ e) :
    ∃ T : Finset (Fin m → β),
      T.card ≤ 2 ^ m * A ^ m * Q ^ (g*m + e*b) ∧
      ∀ s : Finset (Fin m), s.card ≤ b → ∀ f : Fin m → β,
        (∀ j ∈ s, f j ∈ U j) → (∀ j ∉ s, f j ∈ G j) → f ∈ T := by
  classical
  let family (s : Finset (Fin m)) := Fintype.piFinset (fun j ↦ if j ∈ s then U j else G j)
  let candidates : Finset (Finset (Fin m)) := Finset.univ.filter (fun s ↦ s.card ≤ b)
  refine ⟨candidates.biUnion family, ?_, ?_⟩
  · have hCand : candidates.card ≤ 2^m := by
      simpa [candidates] using Finset.card_filter_le (Finset.univ : Finset (Finset (Fin m)))
        (fun s : Finset (Fin m) ↦ s.card ≤ b)
    have hFam (s : Finset (Fin m)) (hs : s ∈ candidates) :
        (family s).card ≤ A^m * Q^(g*m + e*b) := by
      have hsb : s.card ≤ b := (Finset.mem_filter.mp hs).2
      simp only [family, Fintype.card_piFinset]
      calc
        _ ≤ ∏ j : Fin m, (A*Q^g) * (if j ∈ s then Q^e else 1) := by
          apply Finset.prod_le_prod'
          intro j hj
          by_cases hjs : j ∈ s
          · simp only [if_pos hjs]
            exact (hU j).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right A (Nat.pow_pos hQ)))
          · simp only [if_neg hjs, mul_one]
            exact (hG j).trans (Nat.le_mul_of_pos_left _ hA)
        _ = A^m * Q^(g*m + e*s.card) := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_mem]
          simp [pow_add, mul_pow, pow_mul, mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (by gcongr))
    exact (Finset.card_biUnion_le_card_mul candidates family _ hFam).trans
      ((Nat.mul_le_mul_right _ hCand).trans_eq (mul_assoc ..).symm)
  · intro s hs f hfs hfg
    apply Finset.mem_biUnion.mpr
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    by_cases hj : j ∈ s <;> simp [hj, hfs, hfg]

/-- Join a checksum-word family with chart-major energy-word families. -/
theorem near_join_covers {B m k : ℕ} (S : Finset (Fin k → Fin (B+1) → Fin m → ℤ))
    (T : Finset (Fin m → Fin k → ℤ)) :
    ∃ V : Finset (Fin k → Tag B m), V.card ≤ S.card*T.card ∧
      ∀ f ∈ S, ∀ e ∈ T, (fun t ↦ (f t, fun j ↦ e j t)) ∈ V := by
  classical
  let pack (z : (Fin k → Fin (B+1) → Fin m → ℤ) × (Fin m → Fin k → ℤ)) :
      Fin k → Tag B m := fun t ↦ (z.1 t, fun j ↦ z.2 j t)
  refine ⟨(S ×ˢ T).image pack, Finset.card_image_le.trans (Finset.card_product ..).le, ?_⟩
  intro f hf e he
  exact Finset.mem_image.mpr ⟨(f,e), Finset.mem_product.mpr ⟨hf,he⟩,rfl⟩

/-- Compression arithmetic for the exceptional-word bound. `hnear` collects
the common exceptional set and the unrestricted coefficient words on good charts. -/
theorem count_near_from_templates {B m K : ℕ}
    (hcheck : ∃ C : ℕ, ∀ᶠ k : ℕ in Filter.atTop, ∀ R : ℕ,
      1 < R → ∃ T : Finset (Fin k → Fin (B+1) → Fin m → ℤ),
        T.card ≤ (k+1)^C ∧ ∀ a d,
          (fun (t : Fin k) (i : Fin (B+1)) (j : Fin m) ↦
            chart m K R (a+t.val*d) i.val j.val % (checkMod k : ℤ)) ∈ T)
    (hrough : ∃ D : ℕ, ∀ᶠ k : ℕ in Filter.atTop, ∀ R : ℕ, 1 < R →
      ∀ j q : ℕ, 0 < q → ∃ V : Finset (Fin k → ℤ),
        V.card ≤ (k+1)^D * q^(2*(B+1)) ∧ ∀ a d,
          (fun t : Fin k ↦ energy B m K R (a+t.val*d) j % (q:ℤ)) ∈ V)
    (hquad : ∀ k q : ℕ, 0 < q → ∃ V : Finset (Fin k → ℤ), V.card ≤ q^3 ∧
      ∀ A D F : ℤ, (fun t : Fin k ↦ (A + (t.val:ℤ)*D + (t.val:ℤ)^2*F) % (q:ℤ)) ∈ V)
    (hnear : ∀ k R a d : ℕ, 0 < k → 1 < R → Near B m k K R d →
      ∃ s : Finset (Fin m), s.card ≤ 2*(B+1) ∧ ∀ j ∉ s, ∃ A D F : ℤ,
        ∀ t : Fin k, energy B m K R (a+t.val*d) j.val = A + (t.val:ℤ)*D + (t.val:ℤ)^2*F) :
      ∃ C : ℕ, ∀ᶠ k : ℕ in Filter.atTop, ∀ R : ℕ, 1 < R → ∀ q : Fin m → ℕ,
        ∀ Q : ℕ, 2 ≤ Q → (∀ j, 0 < q j ∧ q j ≤ Q) →
        ∃ T : Finset (Fin k → Tag B m), T.card ≤ (k+1)^C * Q^(3*m + 8*(B+1)^2) ∧
          ∀ a d, Near B m k K R d → word k (tag B m k K R q) a d ∈ T := by
  classical
  obtain ⟨C,hC⟩ := hcheck
  obtain ⟨D,hD⟩ := hrough
  refine ⟨C+m+D*m, ?_⟩
  filter_upwards [hC,hD,Filter.eventually_ge_atTop (1:ℕ)] with k hC hD hk
  intro R hR q Q hQ hq
  obtain ⟨S,hS,memS⟩ := hC R hR
  choose G hG memG using (fun j : Fin m ↦ hquad k (q j) (hq j).1)
  choose U hU memU using (fun j : Fin m ↦ hD R hR j.val (q j) (hq j).1)
  have g (j : Fin m) : (G j).card ≤ Q^3 := (hG j).trans (Nat.pow_le_pow_left (hq j).2 _)
  have u (j : Fin m) : (U j).card ≤ (k+1)^D * Q^(2*(B+1)) :=
    (hU j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hq j).2 _))
  obtain ⟨T,hT,memT⟩ := near_cover_charts m (2*(B+1)) ((k+1)^D) Q 3 (2*(B+1)) (by positivity) (by omega) G U g u
  obtain ⟨V,hV,memV⟩ := near_join_covers S T
  refine ⟨V, ?_, ?_⟩
  · refine hV.trans ((Nat.mul_le_mul hS hT).trans ?_)
    have h2 : 2^m ≤ (k+1)^m := Nat.pow_le_pow_left (by omega) _
    have hE : Q^(3*m + 2*(B+1)*(2*(B+1))) ≤ Q^(3*m + 8*(B+1)^2) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith [sq_nonneg (B:ℤ)])
    calc
      _ ≤ (k+1)^C * ((k+1)^m * ((k+1)^D)^m * Q^(3*m + 8*(B+1)^2)) := by gcongr
      _ = _ := by rw [pow_add, pow_add, pow_mul]; ring
  · intro a d hn
    obtain ⟨s,hs,hgood⟩ := hnear k R a d hk hR hn
    let e (j : Fin m) (t : Fin k) := energy B m K R (a+t.val*d) j.val % (q j:ℤ)
    have he : e ∈ T := by
      apply memT s hs e (fun j _ ↦ memU j a d)
      intro j hj
      obtain ⟨ac,bc,cc,hinc⟩ := hgood j hj
      exact (by simpa only [e, hinc] using memG j ac bc cc)
    exact memV _ (memS a d) e he

end E138
