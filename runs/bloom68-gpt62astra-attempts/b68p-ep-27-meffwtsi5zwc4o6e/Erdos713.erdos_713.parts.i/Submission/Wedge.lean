import Submission.WedgeExternal

/-! # The two wedge estimates for the capacity gate

Both results are uniform over all free hosts with the indicated upper degree bound. The
external radius is fixed *before* the order of the host. Sums in these statements use the
ordered-pair conventions of `Submission.Count`.

Proof interfaces for §3 of the capacity argument:
* `sample` extracts a matching of rich flags; `Pool.mass` counts intersections between
  *distinct* flags. `subdivision` chooses the roots, not just the port addresses.
* `embed` reserves all root endpoints up front and forbids every previously used label at
  each insertion. Thus ports need not lie in a globally separate pool: the selected ports
  avoid their own test endpoints by `mem_ports` and looplessness, and avoid the old labels
  by `Offer.newPort`.
* `slot_bound` pays for all eight line ports per test, including inactive tests in the compiled
  gate. The total batch size is `10 + 8*(u k + v k)`. Extra dummy batches supply the padding.
* `tail_scale` rules out a large high-centre contribution in `Pool.mass_le_tail`. This gives
  `external_scale` a clean-star candidate density independent of its eventual radius.
-/
namespace E713.Wedge
open Gate SimpleGraph Filter
noncomputable section

private theorem rescale {k C d : ℕ} {K δ : ℝ} (hK : K ≤ C) (hd : 0 < d) (hδ : 16 ≤ (d:ℝ)*δ)
    (w : (n : ℕ) → SimpleGraph (Fin n) → ℕ)
    (bound : ∀ᶠ m : ℕ in atTop, ∀ n, n ≤ m^2 → ∀ G : SimpleGraph (Fin n), (graph k).Free G →
      (∀ x, (nb G x).card ≤ C*m) → d*w n G < m^4) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (graph k).Free G →
      (∀ x, ((nb G x).card : ℝ) ≤ K * Real.sqrt n) → (w n G : ℝ) ≤ δ*(n:ℝ)^2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp bound
  filter_upwards [eventually_ge_atTop (M^2),eventually_ge_atTop 1] with n hn hn' G free deg
  let m := ⌈Real.sqrt (n:ℝ)⌉₊
  have hs : Real.sqrt (n:ℝ) ≤ m := Nat.le_ceil _
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hnm : n ≤ m^2 := by exact_mod_cast sq ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  have hm : M ≤ m := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hn.trans hnm)
  have hp := hM m hm n hnm G free (fun x => by
    have h := (deg x).trans (mul_le_mul hK hs (Real.sqrt_nonneg _) (Nat.cast_nonneg C))
    exact_mod_cast h)
  have hmr : (m:ℝ) ≤ 2*Real.sqrt (n:ℝ) := by
    have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n:ℝ)); have h' := Real.one_le_sqrt.mpr (show 1 ≤ (n:ℝ) by exact_mod_cast hn')
    dsimp [m]; linarith
  apply le_of_mul_le_mul_left (a := (d:ℝ)) _ (Nat.cast_pos.mpr hd)
  calc (d:ℝ)*w n G ≤ (m:ℝ)^4 := by exact_mod_cast hp.le
       _ ≤ (2*Real.sqrt (n:ℝ))^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmr 4
       _ = 16*(Real.sqrt (n:ℝ)^2)^2 := by ring
       _ = 16*(n:ℝ)^2 := by rw [sq]
       _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hδ (sq_nonneg (n:ℝ))

private theorem parameters {K δ : ℝ} (hδ : 0 < δ) : ∃ C d : ℕ, 0 < C ∧ K ≤ C ∧ 0 < d ∧ 16 ≤ (d:ℝ)*δ := by
  let d := ⌈16/δ⌉₊+1
  refine ⟨⌈K⌉₊+1,d,Nat.succ_pos _,?_,Nat.succ_pos _,?_⟩
  · push_cast; linarith [Nat.le_ceil K]
  · apply (div_le_iff₀ hδ).mp; dsimp [d]; push_cast; linarith [Nat.le_ceil (16/δ)]

/-- High-codegree ordered wedge mass is `o(n²)` at the gate cap. -/
theorem tail_estimate (k : ℕ) (_hk : 1 ≤ k) {K δ : ℝ} (_hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (graph k).Free G →
      (∀ x, ((nb G x).card : ℝ) ≤ K * Real.sqrt n) →
      (tail G (cap k) : ℝ) ≤ δ*(n:ℝ)^2 := by
  obtain ⟨C,d,hC,hK,hd,hδ'⟩ := parameters (K := K) hδ
  apply rescale hK hd hδ' (fun _ G => tail G (cap k))
  filter_upwards [tail_scale k d C hC] with m h n hn G free deg
  exact h G (by simpa only [Fintype.card_fin] using hn) free deg

/-- For each fixed accuracy there is a positive off-scale radius working for all large hosts. -/
theorem badWedges_estimate (k : ℕ) (_hk : 1 ≤ k) {K δ : ℝ} (_hK : 0 < K) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (graph k).Free G →
      (∀ x, ((nb G x).card : ℝ) ≤ K * Real.sqrt n) →
      (badWedges G τ (extra k) : ℝ) ≤ δ*(n:ℝ)^2 := by
  obtain ⟨C,d,hC,hK,hd,hδ'⟩ := parameters (K := K) hδ
  obtain ⟨E,hE,h⟩ := external_scale k d C hC
  refine ⟨radius E,by unfold radius; positivity,?_⟩
  apply rescale hK hd hδ' (fun _ G => badWedges G (radius E) (extra k))
  filter_upwards [h] with m hm n hn G free deg
  exact hm G (by simpa only [Fintype.card_fin] using hn) free deg

end
end E713.Wedge
