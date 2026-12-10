import Submission.R970.AnnularEndpoints10

/-! # Actual sites on a fitted rational terminal column -/
namespace Erdos970.GraphBridge
open Erdos970.Annulus Finset Filter Real Topology
noncomputable section

/-- The translated class in the quotient variable. Only used at unit slopes. -/
def localBin (T t : ℕ) (b : ℕ → ℕ) (p : ℕ) :=
  (((b p : ZMod p) - (t : ZMod p)) * (T : ZMod p)⁻¹).val

theorem affine_hit_iff {T t y p : ℕ} (hp : 0 < p) (hc : T.Coprime p) (b : ℕ → ℕ) :
    t + T*y ≡ b p [MOD p] ↔ y ≡ localBin T t b p [MOD p] := by
  let : NeZero p := ⟨hp.ne'⟩
  simp only [← ZMod.natCast_eq_natCast_iff, localBin, ZMod.natCast_zmod_val, Nat.cast_add,Nat.cast_mul]
  have hinv := ZMod.mul_inv_of_unit (T:ZMod p) ((ZMod.isUnit_iff_coprime T p).mpr hc)
  constructor
  · intro h
    rw [← h, add_sub_cancel_left]
    calc (y : ZMod p) = (T * (T:ZMod p)⁻¹)*y := by rw [hinv,one_mul]
         _ = _ := by ring
  · intro h
    rw [h]
    calc
      _ = t + ((b p : ZMod p)-t)*((T:ZMod p)*(T:ZMod p)⁻¹) := by ring
      _ = _ := by rw [hinv,mul_one,add_sub_cancel]

/-- Shape is definitionally that of the reduced graph in the cofactor count. -/
def x (a : ℤ) (b P : ℕ) : ℕ := ((a : ZMod P) * (b : ZMod P)⁻¹).val

def site (a : ℤ) (b P j : ℕ) := x a b P + P*j

def markedIndices (a : ℤ) (b : ℕ) (Q : ℝ) (c : ℕ → ℕ) (F E : Finset ℕ) (P : ℕ) :=
  (Icc 1 (⌊Q⌋₊-2)).filter fun j => (∀ p ∈ F, ¬ site a b P j ≡ c p [MOD p]) ∧
    ∃ p ∈ E, site a b P j ≡ c p [MOD p]

/-- Includes negative or distant rational sources; there is no size assumption
on `B` or its numerator in the finite comparison. -/
def rowSource (T t : ℕ) (B : ℚ) : ℚ := (B-t)/T

def Fits (B : ℚ) (P : ℕ) (z : ℕ) := (B.den : ℤ)*z ≡ B.num [ZMOD (P : ℤ)]

private theorem row_cross (B : ℚ) {T t : ℕ} (hT : 0<T) :
    let A := rowSource T t B
    (B.num - (B.den:ℤ)*t)*(A.den:ℤ) = (B.den:ℤ)*T*A.num := by
  let A := rowSource T t B
  have hh : (A.num:ℚ)/(A.den:ℚ) = ((B.num:ℚ)/(B.den:ℚ)-t)/T := by
    rw [Rat.num_div_den A,Rat.num_div_den B]; rfl
  have ha : (A.den:ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  have hb : (B.den:ℚ) ≠ 0 := by exact_mod_cast B.den_ne_zero
  have ht : (T:ℚ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp [ha,hb,ht] at hh
  have he : ((B.num:ℚ) - (B.den:ℚ)*t)*(A.den:ℚ) = (B.den:ℚ)*T*A.num := by linarith only [hh]
  exact_mod_cast he

theorem fit_digit (B : ℚ) {T t P z : ℕ} (hT : 0<T) (hp : 0<P) (hB : B.den.Coprime P)
    (hA : (rowSource T t B).den.Coprime P) (hf : Fits B P z) :
    t + T * x (rowSource T t B).num (rowSource T t B).den P ≡ z [MOD P] := by
  let A := rowSource T t B
  let : NeZero P := ⟨hp.ne'⟩
  have hAi := ZMod.mul_inv_of_unit (A.den : ZMod P) ((ZMod.isUnit_iff_coprime A.den P).mpr hA)
  have hBi := ZMod.mul_inv_of_unit (B.den : ZMod P) ((ZMod.isUnit_iff_coprime B.den P).mpr hB)
  have hc := congrArg (Int.castRingHom (ZMod P)) (row_cross (t:=t) B hT)
  change (Int.castRingHom (ZMod P)) ((B.num - (B.den:ℤ)*t)*(A.den:ℤ)) =
    (Int.castRingHom (ZMod P)) ((B.den:ℤ)*T*A.num) at hc
  simp only [map_mul,map_sub,Int.coe_castRingHom, Int.cast_natCast] at hc
  have hcast := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hf
  simp only [Int.cast_mul, Int.cast_natCast] at hcast
  rw [← hcast] at hc
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [x, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  change (t : ZMod P)+T*((A.num : ZMod P)*(A.den : ZMod P)⁻¹) = z
  linear_combination (norm := ring_nf) -((B.den : ZMod P)⁻¹*(A.den : ZMod P)⁻¹)*hc +
    -((t:ZMod P)-z)*(B.den : ZMod P)*(B.den : ZMod P)⁻¹*hAi -
    ((t:ZMod P)-z+T*(A.num:ZMod P)*(A.den:ZMod P)⁻¹)*hBi

lemma Fits.coprime {B : ℚ} {P z : ℕ} (hf : Fits B P z) (hP : P.Prime) : B.den.Coprime P := by
  apply Nat.Coprime.symm; apply hP.coprime_iff_not_dvd.mpr; intro hpd
  have hc : (P:ℤ) ∣ (B.den:ℤ) := by exact_mod_cast hpd
  have hn : (P:ℤ) ∣ B.num := Int.modEq_zero_iff_dvd.mp (hf.symm.trans
    (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hc _)))
  exact hP.not_dvd_one (B.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hn) hpd)

/-- Send the *distinct* selected graph indices to ordinary sites of the same
row. The surplus of two indices ensures that even the last image stays below H. -/
theorem embed {a : ℤ} {b P T t r H start : ℕ} {Q : ℝ} {label : ℕ → ℕ} {F E : Finset ℕ}
    (hstart : start ≤ 1) (hT : 0<T) (hP : 0<P) (ht : t<T) (hcop : T.Coprime P)
    (hQ : 0≤Q) (hlen : Q ≤ (H:ℝ)/(T*P:ℕ))
    (hsmall : ∀ p ∈ F∪E, 0 < p ∧ T.Coprime p)
    (hrT : r ≡ t [MOD T]) (hrP : t + T*x a b P ≡ r [MOD P]) :
    (markedIndices a b Q (localBin T t label) F E P).card ≤
      (markedSites start H (T*P) r label F E).card := by
  let : NeZero P := ⟨hP.ne'⟩
  have hx : x a b P < P := ZMod.val_lt _
  have hm : (T*P)*⌊Q⌋₊ ≤ H := by
    have hr := (le_div_iff₀ (by exact_mod_cast Nat.mul_pos hT hP : 0 < ((T*P:ℕ):ℝ))).mp hlen
    have h := (mul_le_mul_of_nonneg_right (Nat.floor_le hQ) (Nat.cast_nonneg (T*P))).trans hr
    rw [mul_comm] at h
    exact_mod_cast h
  apply card_le_card_of_injOn (fun j => t + T * site a b P j)
  · intro j hj
    obtain ⟨hj,hF,p,hp,hE⟩ := mem_filter.mp hj
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    have h1 : 0 < site a b P j := by dsimp [site]; positivity
    have hlo : start ≤ t + T*site a b P j := hstart.trans (Nat.le_add_left_of_le (Nat.mul_pos hT h1))
    have hhi : t + T*site a b P j < H := calc
      _ < T + T*(x a b P+ P*j) := Nat.add_lt_add_right ht _
      _ = T*(x a b P+1 + P*j) := by ring
      _ ≤ T*(P+P*j) := Nat.mul_le_mul_left T (Nat.add_le_add_right hx _)
      _ = (T*P)*(j+1) := by ring
      _ ≤ H := (Nat.mul_le_mul_left (T*P) (by omega : j+1 ≤ ⌊Q⌋₊)).trans hm
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi.trans_le (Nat.le_add_left ..)⟩, ?_⟩,?_,?_⟩
    · apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      constructor
      · refine Nat.ModEq.trans ?_ hrT.symm; simp [Nat.ModEq]
      · refine Nat.ModEq.trans ?_ hrP
        change t + T * site a b P j ≡ t + T*x a b P [MOD P]
        rw [show t+T*site a b P j = t+T*x a b P + P*(T*j) by dsimp [site]; ring]; simp [Nat.ModEq]
    · intro q hq; have hs := hsmall q (mem_union_left _ hq)
      exact fun h => hF q hq ((affine_hit_iff hs.1 hs.2 label).mp h)
    · have hs := hsmall p (mem_union_right _ hp)
      exact ⟨p,hp,(affine_hit_iff hs.1 hs.2 label).mpr hE⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hP (Nat.add_left_cancel
      (Nat.eq_of_mul_eq_mul_left hT (Nat.add_left_cancel h)))

/-- Only the *terminal* must match the economical source; all small labels
are used as given and tested on the graph, not assumed to match the source. -/
theorem fit_card (B : ℚ) {P T t r H start : ℕ} {Q : ℝ} {label : ℕ → ℕ} {F E : Finset ℕ}
    (hstart : start ≤ 1) (hT : 0<T) (hP : P.Prime) (ht : t<T) (hcop : T.Coprime P)
    (hQ : 0≤Q) (hlen : Q ≤ (H:ℝ)/(T*P:ℕ)) (hsmall : ∀p ∈ F∪E, 0<p ∧ T.Coprime p)
    (hrT : r ≡ t [MOD T]) (hrP : r ≡ label P [MOD P])
    (hden : (rowSource T t B).den < P) (hf : Fits B P (label P)) :
    let A := rowSource T t B
    (markedIndices A.num A.den Q (localBin T t label) F E P).card ≤
      (markedSites start H (T*P) r label F E).card := by
  have hA : (rowSource T t B).den.Coprime P := Nat.Coprime.symm (hP.coprime_iff_not_dvd.mpr
    (fun h => hden.not_ge (Nat.le_of_dvd (rowSource T t B).den_pos h)))
  exact embed hstart hT hP.pos ht hcop hQ hlen hsmall hrT
    ((fit_digit B hT hP.pos (hf.coprime hP) hA hf).trans hrP.symm)

/-- Each artificial graph slope has the same cap as a normal `j`-progression,
including at terminals where its residue is not the original label. -/
theorem graph_cap : ∃ C > (0:ℝ), ∀ᶠ Q : ℝ in atTop, ∀ (a : ℤ) (b P : ℕ) (c : ℕ → ℕ),
    (∀p ∈ inner Q, P.Coprime p) → ((markedIndices a b Q c (inner Q) (marks Q) P).card : ℝ) ≤ C*(Q/log Q) := by
  obtain ⟨C,hC,hcap⟩ := uniform_cap
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),hcap] with Q hQ hupper
  intro a b P c hp
  let N := ⌊Q⌋₊-2
  have hN : (N:ℝ) ≤ Q := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by linarith))
  have h := hupper 1 N 1 0 (localBin P (x a b P) c) zero_lt_one (by norm_num; linarith)
    (fun _ _ => Nat.coprime_one_left _)
  apply le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
  intro j hj
  obtain ⟨h1,h2,_⟩ := mem_filter.mp hj
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp h1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo,by change j<1+(⌊Q⌋₊-2); omega⟩, Nat.modEq_one⟩, ?_⟩
  intro p hpf hhit
  exact h2 p hpf ((affine_hit_iff (Nat.prime_of_mem_primesLE hpf).pos (hp p hpf) c).mpr hhit)

/-- Exact reparametrization, including marks and misses, rather than a union
or count of possibly repeated graph indexing paths. -/
theorem graph_eq_sites (a : ℤ) (b P : ℕ) (Q : ℝ) (c : ℕ → ℕ) (F E : Finset ℕ)
    (hcop : ∀p ∈ F∪E, 0<p ∧ P.Coprime p) :
    markedIndices a b Q c F E P =
      markedSites 1 (⌊Q⌋₊-2) 1 0 (localBin P (x a b P) c) F E := by
  ext j
  simp only [markedIndices, markedSites, lane, mem_filter,mem_Icc,mem_Ico, Nat.modEq_one, and_true]
  have h1 : (1≤j ∧ j≤⌊Q⌋₊-2) ↔ 1≤j ∧ j<1+(⌊Q⌋₊-2) := by omega
  rw [h1]; apply and_congr_right; intro _
  have heq (p) (hm : p∈F∪E) : site a b P j ≡ c p [MOD p] ↔ j ≡ localBin P (x a b P) c p [MOD p] :=
    affine_hit_iff (hcop p hm).1 (hcop p hm).2 c
  constructor
  · rintro ⟨h,q,hq,hh⟩
    exact ⟨fun p hp ht => h p hp ((heq p (mem_union_left _ hp)).mpr ht),q,hq,(heq q (mem_union_right _ hq)).mp hh⟩
  · rintro ⟨h,q,hq,hh⟩
    exact ⟨fun p hp ht => h p hp ((heq p (mem_union_left _ hp)).mp ht),q,hq,(heq q (mem_union_right _ hq)).mpr hh⟩

/-- True on-source comparison and off-source cap over one full box. The
artificial values themselves are defined for every P, not just the fit set. -/
theorem source_data {γ : Type*} {J K : ℕ} {L Q c C c₂ : ℝ}
    (D : EndpointColumnBounds J K L Q c C) (hQ : 0 ≤ Q)
    (S : Finset ℕ) (G : Finset γ) (H : ℕ) (T t : γ → ℕ) (r label : ℕ → ℕ) (B : ℚ)
    (hreal : ∀ g∈G, 0<T g ∧ t g < T g ∧ ∀p∈inner Q ∪ marks Q, (T g).Coprime p)
    (hterm : ∀P∈S, P.Prime ∧ ∀p∈inner Q ∪ marks Q, P.Coprime p)
    (hrow : ∀ P∈S, ∀g∈G, (T g).Coprime P ∧ Q ≤ (H:ℝ)/(T g*P:ℕ) ∧
      r (T g*P) ≡ t g [MOD T g] ∧ r (T g*P) ≡ label P [MOD P] ∧ (rowSource (T g) (t g) B).den < P)
    (hmean : ∀g∈G, let A := rowSource (T g) (t g) B
      c₂*(Q/log Q)*S.card ≤ ((∑ P ∈ S, (markedIndices A.num A.den Q (localBin (T g) (t g) label)
        (inner Q) (marks Q) P).card : ℕ):ℝ)) :
    ∃ art : ℕ → γ → ℕ,
      (∀g∈G, c₂*(Q/log Q)*S.card ≤ ((∑ P ∈ S, art P g : ℕ):ℝ)) ∧
      (∀P∈S,∀g∈G,(art P g : ℝ) ≤ C*(Q/log Q)) ∧
      ∀ start ≤ 1, ∀ P∈S, Fits B P (label P) → ∀g∈G, art P g ≤
        (markedSites start H (T g*P) (r (T g*P)) label (inner Q) (marks Q)).card := by
  let art := fun P g => let A := rowSource (T g) (t g) B
                        (markedIndices A.num A.den Q (localBin (T g) (t g) label) (inner Q) (marks Q) P).card
  have hpr (p) (hp : p∈inner Q∪marks Q) : 0 < p := by
    rcases mem_union.mp hp with h|h
    · exact (Nat.prime_of_mem_primesLE h).pos
    · exact (Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1).pos
  refine ⟨art,hmean,?_,?_⟩
  · intro P hp g _hg
    dsimp only [art]
    rw [graph_eq_sites _ _ _ Q _ _ _ (fun p h => ⟨hpr p h,(hterm P hp).2 p h⟩)]
    apply D.cap 1 _ 1 0 _ zero_lt_one _ (fun _ _ => Nat.coprime_one_left _)
    rw [Nat.cast_one,div_one]; calc
      _ ≤ (⌊Q⌋₊:ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      _ ≤ 2*Q := by linarith only [Nat.floor_le hQ,hQ]
  · intro start hstart P hp hf g hg
    obtain ⟨hc,hr,h1,h2,hden⟩ := hrow P hp g hg
    obtain ⟨hT,ht,hsmall⟩ := hreal g hg
    exact fit_card B hstart hT (hterm P hp).1 ht hc hQ hr (fun p h => ⟨hpr p h,hsmall p h⟩)
      h1 h2 hden hf

end
end Erdos970.GraphBridge
