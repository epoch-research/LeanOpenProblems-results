import Submission.Proof.F23

/-! A simultaneous lift of all queried prime phases to every bounded squareful
modulus in an opened gcd/Möbius sum. One single integer representative works on every
row, including ramification of a prime in the host denominator. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.CRT23
open Finset
open Erdos970.Masked23 (clippedErr)
noncomputable section

/-- All prime divisors are in the queried bank `P` and have the specified color. -/
def Pure (P : Finset ℕ) (F : Set ℕ) (n : ℕ) : Prop := ∀ p∈n.primeFactors, p∈P ∧ p∈F

/-- Colors need to correspond to actual matching only within the queried prime bank. -/
structure Data (v : ℕ) (A b : ℤ) (P : Finset ℕ) (F : Set ℕ) : Prop where
  red : IsCoprime A (v:ℤ)
  prime : ∀ p∈P,p.Prime
  match_iff : ∀ p∈P, (p∈F ↔ (p:ℤ) ∣ (v:ℤ)*b-A)

variable {v M : ℕ} {A b : ℤ} {P : Finset ℕ} {F : Set ℕ}

private theorem disjoint_prime {s w : ℕ} (hs : 0<s) (hw : 0<w) (hF : Pure P F s) (hE : Pure P Fᶜ w) : s.Coprime w := by
  apply Nat.coprime_of_dvd; intro p hpri hp1 hp2
  exact (hE _ (hpri.mem_primeFactors hp2 hw.ne')).2 ((hF _ (hpri.mem_primeFactors hp1 hs.ne')).2)

theorem good_unit (h : Data v A b P F) {s : ℕ} (hs:0<s) (hF : Pure P F s) : s.Coprime v := by
  apply Nat.coprime_of_dvd; intro p hpri hps hpv
  obtain ⟨hp,hpf⟩ := hF _ (hpri.mem_primeFactors hps hs.ne')
  have hpv' : (p:ℤ) ∣ (v:ℤ) := by exact_mod_cast hpv
  have hd := (h.match_iff _ hp).1 hpf
  have hA : (p:ℤ)∣A := by simpa using dvd_sub (hpv'.mul_right b) hd
  exact (Nat.prime_iff_prime_int.1 hpri).not_isUnit (h.red.isUnit_of_dvd' hA hpv')

theorem off_unit (h : Data v A b P F) {w : ℕ} (hw:0<w) (hE : Pure P Fᶜ w) :
    IsCoprime (A-(v:ℤ)*b) ((v*w:ℕ):ℤ) := by
  have hd : IsCoprime (v:ℤ) (A-(v:ℤ)*b) := by simpa [sub_eq_add_neg] using h.red.symm.add_mul_left_right (-b)
  have hh : w.Coprime (A-(v:ℤ)*b).natAbs := by
    apply Nat.coprime_of_dvd; intro p hpri hpw hpd
    have hp := hE _ (hpri.mem_primeFactors hpw hw.ne')
    have he := Int.natCast_dvd.2 hpd
    exact hp.2 ((h.match_iff _ hp.1).2 (by simpa using (dvd_neg.2 he)))
  have hh' : IsCoprime (w:ℤ) (A-(v:ℤ)*b) := Int.isCoprime_iff_nat_coprime.2 (by simpa only [Int.natAbs_natCast] using hh)
  exact_mod_cast (hd.mul_left hh').symm

/-- A single lift; note that `c mod w=b mod w` is promised for all *squareful* `w`. -/
structure Lift (M v : ℕ) (A b : ℤ) (P : Finset ℕ) (F : Set ℕ) where
  c : ℤ
  phase : ∀ p∈P, Int.ModEq p c b
  on_all : ∀ s∈Icc 1 M, Pure P F s → (s:ℤ)∣(v:ℤ)*c-A
  off_all : ∀ w∈Icc 1 M, Pure P Fᶜ w → Int.ModEq w c b

/-- No bound on the representative itself is needed. Rather than factorizing a huge
primorial, combine the full two products of ALL bounded moduli of each pure color. -/
theorem lift_exists (h : Data v A b P F) (hM : ∀ p∈P,p≤M) : Nonempty (Lift M v A b P F) := by
  classical
  let G := (Icc 1 M).filter (Pure P F)
  let E := (Icc 1 M).filter (Pure P Fᶜ)
  let S := ∏ s∈G,s
  let W := ∏ w∈E,w
  have hco : S.Coprime W := Nat.Coprime.prod_left (fun s hs ↦ Nat.Coprime.prod_right (fun w hw ↦
    disjoint_prime (mem_Icc.1 (mem_filter.1 hs).1).1 (mem_Icc.1 (mem_filter.1 hw).1).1 (mem_filter.1 hs).2 (mem_filter.1 hw).2))
  have hsv : S.Coprime v := Nat.Coprime.prod_left (fun s hs ↦ good_unit h (mem_Icc.1 (mem_filter.1 hs).1).1 (mem_filter.1 hs).2)
  have hvw : IsCoprime ((v:ℤ)*W) (S:ℤ) := by exact_mod_cast (hsv.mul_right hco).symm.isCoprime
  obtain ⟨u,t,he⟩ := hvw
  let c := b+(W:ℤ)*u*(A-v*b)
  have hW : (W:ℤ) ∣ b-c := by refine ⟨-(u*(A-v*b)),?_⟩; dsimp only [c]; ring
  have hS : (S:ℤ) ∣ v*c-A := by
    refine ⟨-t*(A-v*b),?_⟩; dsimp only [c]; linear_combination (A-v*b)*he
  have on_ (s) (hs : s∈Icc 1 M) (hF : Pure P F s) : (s:ℤ) ∣ (v:ℤ)*c-A :=
    Int.natCast_dvd_natCast.2 (dvd_prod_of_mem id (mem_filter.2 ⟨hs,hF⟩ : s∈G)) |>.trans hS
  have off_ (w) (hw : w∈Icc 1 M) (hE : Pure P Fᶜ w) : Int.ModEq w c b := Int.modEq_iff_dvd.2 <|
    Int.natCast_dvd_natCast.2 (dvd_prod_of_mem id (mem_filter.2 ⟨hw,hE⟩ : w∈E)) |>.trans hW
  refine ⟨⟨c,fun p hp ↦ ?_,on_,off_⟩⟩
  have hpri := h.prime _ hp
  have hI := mem_Icc.2 ⟨hpri.one_le,hM _ hp⟩
  have hf : p.primeFactors = {p} := by simpa using (Nat.primeFactors_prime_pow (k:=1) (by decide) hpri)
  by_cases hpf : p∈F
  · have hP : Pure P F p := fun q hq ↦ (mem_singleton.1 (hf ▸ hq)) ▸ ⟨hp,hpf⟩
    have hc1 := on_ p hI hP
    have hc2 := (h.match_iff _ hp).1 hpf
    apply Int.modEq_iff_dvd.2 ((good_unit h hpri.pos hP).isCoprime.dvd_of_dvd_mul_left ?_)
    convert dvd_sub hc2 hc1 using 1; ring
  · exact off_ p hI (fun q hq ↦ (mem_singleton.1 (hf ▸ hq)) ▸ ⟨hp,hpf⟩)


theorem data_of_phases (red : IsCoprime A (v:ℤ)) (hp : ∀p∈P,p.Prime) (r : ℕ → ℤ)
    (hphase : ∀ p∈P,Int.ModEq p b (r p))
    (halign : ∀p∈P, p∈F ↔ (¬p∣v) ∧ (p:ℤ)∣v*r p-A) : Data v A b P F := by
  refine ⟨red,hp,fun p hm ↦ ?_⟩
  rw [halign p hm]
  have he := (hphase p hm).dvd
  have hes : (p:ℤ) ∣ (v:ℤ)*r p - v*b := by simpa only [mul_sub] using he.mul_left (v:ℤ)
  constructor
  · rintro ⟨-,hd⟩; convert dvd_sub hd hes using 1 <;> first | rfl | ring
  · intro hd
    refine ⟨?_,by convert dvd_add hd hes using 1 <;> first | rfl | ring⟩
    intro hpv
    have h' : (p:ℤ)∣(v:ℤ) := by exact_mod_cast hpv
    have hA : (p:ℤ)∣A := by simpa using dvd_sub (h'.mul_right b) hd
    exact (Nat.prime_iff_prime_int.1 (hp _ hm)).not_isUnit (red.isUnit_of_dvd' hA h')

theorem joined_iff (h : Data v A b P F) (L : Lift M v A b P F) {w s : ℕ}
    (hw : w∈Icc 1 M) (hs : s∈Icc 1 M) (hbad : Pure P Fᶜ w) (hgood : Pure P F s) (x:ℤ) :
    Int.ModEq (w*s:ℕ) x L.c ↔ Int.ModEq w x b ∧ (s:ℤ) ∣ (v:ℤ)*x-A := by
  have hd := L.on_all s hs hgood
  have he := L.off_all w hw hbad
  have hv := (good_unit h (mem_Icc.1 hs).1 hgood).isCoprime
  have hc := (disjoint_prime (mem_Icc.1 hs).1 (mem_Icc.1 hw).1 hgood hbad).symm.isCoprime
  constructor
  · intro H
    have h₁ := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 (dvd_mul_right w s)) H
    have h₂ := (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 (dvd_mul_left s w)) H).dvd
    refine ⟨h₁.trans he,?_⟩
    convert dvd_sub hd (h₂.mul_left (v:ℤ)) using 1 <;> first | rfl | ring
  · rintro ⟨hxb,hsa⟩
    have H := (hxb.trans he.symm).dvd
    apply Int.modEq_iff_dvd.2
    rw [Nat.cast_mul]; apply hc.mul_dvd H (hv.dvd_of_dvd_mul_left ?_)
    convert dvd_sub hd hsa using 1; ring

/-- Delete the integer rational host when it exists, and otherwise delete one external
point; the deletion is always equivalent to the direct `vx≠A` site condition. -/
def anchor (a A : ℤ) (v : ℕ) : ℤ := if (v:ℤ)∣A then A/v else a-1

theorem anchor_iff {a x : ℤ} (hx : a≤x) (hv : 0<v) :
    x≠anchor a A v ↔ (v:ℤ)*x≠A := by
  unfold anchor
  by_cases hd : (v:ℤ)∣A
  · have he : (v:ℤ)*(A/v)=A := Int.mul_ediv_cancel' hd
    rw [if_pos hd]; apply not_congr; constructor
    · intro h; simpa only [h] using he
    · intro h; exact mul_left_cancel₀ (by exact_mod_cast hv.ne' : (v:ℤ)≠0) (h.trans he.symm)
  · rw [if_neg hd]; refine ⟨fun _ h ↦ hd (h ▸ dvd_mul_right ..),fun _ ↦ by omega⟩

/-- Simultaneous actual small-period forms, with signed (x,y] endpoints matching the
counting modules. The orientation uses `t≡b mod w`, i.e. `w | t-b`. -/
theorem clipped_join (h : Data v A b P F) (L : Lift M v A b P F) (a : ℤ) (H : ℕ)
    {w s : ℕ} (hw : w∈Icc 1 M) (hs : s∈Icc 1 M) (hbad : Pure P Fᶜ w) (hgood : Pure P F s) (hv : 0<v) :
    clippedErr a H (anchor a A v) (w*s) L.c =
      (((Ioc (a-1) (a+H-1)).filter (fun x ↦ (w:ℤ)∣x-b ∧ (s:ℤ)∣v*x-A ∧ (v:ℤ)*x≠A)).card:ℝ) - H/(w*s:ℝ) := by
  rw [clippedErr,Nat.cast_mul (α:=ℝ),Ioc_sub_one_sub_one_eq_Ico]
  congr 3
  ext x; simp only [mem_erase,mem_filter,mem_Ico,joined_iff h L hw hs hbad hgood]
  constructor
  · rintro ⟨hx,⟨ha,hh⟩,hxw,hxs⟩
    exact ⟨⟨ha,hh⟩,hxw.symm.dvd,hxs,(anchor_iff ha hv).1 hx⟩
  · rintro ⟨⟨ha,hh⟩,hxw,hxs,hx⟩
    exact ⟨(anchor_iff ha hv).2 hx,⟨ha,hh⟩,(Int.modEq_iff_dvd.2 hxw).symm,hxs⟩

theorem bad_or_outside_no_anchor (h : Data v A b P F) {w : ℕ} (hw : 0<w) (hbad : Pure P Fᶜ w)
    (a : ℤ) (H : ℕ) (hy : w≠1 ∨ ∀ x∈Ico a (a+H), (v:ℤ)*x≠A) :
    ∀ x∈Ico a (a+H), (w:ℤ)∣x-b → (v:ℤ)*x≠A := by
  intro x hx hd
  rcases hy with hy|hy
  · intro hEq
    have hprim := off_unit h hw hbad
    have h1 : (w:ℤ)∣A-(v:ℤ)*b := by rw [←hEq,←mul_sub]; exact hd.mul_left _
    have h2 : (w:ℤ)∣((v*w:ℕ):ℤ) := Int.natCast_dvd_natCast.2 (dvd_mul_left ..)
    have hh := Int.isUnit_iff.1 (hprim.isUnit_of_dvd' h1 h2)
    omega
  · exact hy x hx

/-- Full saw count in the two regimes where the clipped site cannot occur: a genuine
offhost prime, or an interval excluding the host. Covers both small and large `v`. -/
theorem full_join (h : Data v A b P F) (L : Lift M v A b P F) (a : ℤ) (H : ℕ)
    {w s : ℕ} (hw : w∈Icc 1 M) (hs : s∈Icc 1 M) (hbad : Pure P Fᶜ w) (hgood : Pure P F s) (hv : 0<v)
    (hy : w≠1 ∨ ∀ x∈Ico a (a+H), (v:ℤ)*x≠A) :
    clippedErr a H (anchor a A v) (w*s) L.c =
      (((Ioc (a-1) (a+H-1)).filter (fun x ↦ (w:ℤ)∣x-b ∧ (s:ℤ)∣v*x-A)).card:ℝ) - H/(w*s:ℝ) := by
  rw [clipped_join h L a H hw hs hbad hgood hv,Ioc_sub_one_sub_one_eq_Ico]
  congr 3
  ext x; simp only [mem_filter]; constructor
  · rintro ⟨hx,hw,hs,-⟩; exact ⟨hx,hw,hs⟩
  · rintro ⟨hx,hwx,hsx⟩; exact ⟨hx,hwx,hsx,bad_or_outside_no_anchor h (mem_Icc.1 hw).1 hbad a H hy x hx hwx⟩


/-- When the period `vw` is nontrivial, the host cannot be a removed site on the
joined congruence class; for trivial period the same holds if one endpoint is far. -/
theorem full_join_of_period_or_far (h : Data v A b P F) (L : Lift M v A b P F) (a : ℤ) (H : ℕ)
    {w s : ℕ} (hw : w∈Icc 1 M) (hs : s∈Icc 1 M) (hbad : Pure P Fᶜ w) (hgood : Pure P F s) (hv : 0<v)
    (hroute : v*w≠1 ∨ (v:ℤ)*H < max |(v:ℤ)*(a-1)-A| |(v:ℤ)*(a+H-1)-A|) :
    clippedErr a H (anchor a A v) (w*s) L.c =
      (((Ioc (a-1) (a+H-1)).filter (fun x ↦ (w:ℤ)∣x-b ∧ (s:ℤ)∣v*x-A)).card:ℝ) - H/(w*s:ℝ) := by
  apply full_join h L a H hw hs hbad hgood hv
  rcases hroute with hP|hfar
  · by_cases he : w=1
    · right; intro x _ hEq
      have hval := Int.isUnit_iff.1 (h.red.symm.isUnit_of_dvd (hEq ▸ dvd_mul_right ..))
      rcases hval with hval|hval
      · have h1 : v=1 := by exact_mod_cast hval
        simp_all
      · omega
    · exact Or.inl he
  · right; intro x hx hEq
    obtain ⟨ha,hb⟩ := mem_Ico.1 hx
    rw [←hEq] at hfar
    have ha1 : a-1 ≤ x := by omega
    have hb1 : x ≤ a+H-1 := by omega
    have hle1 := mul_le_mul_of_nonneg_left ha1 (Int.natCast_nonneg v)
    have hle2 := mul_le_mul_of_nonneg_left hb1 (Int.natCast_nonneg v)
    rw [abs_of_nonpos (sub_nonpos.2 hle1),abs_of_nonneg (sub_nonneg.2 hle2),lt_max_iff] at hfar
    rcases hfar with hfar|hfar <;> linarith only [hfar,hle1,hle2]

/-- Construct simultaneously the offhost phase `b` and the single all-level lift.
The `Lift.c` here is the integer to pass to `Masked23.host_level` as its CRT argument;
all eventual small/large-period joined-site counts use `b` as their residue modulo `w`.
The `max` for the upper modulus budget permits banks reaching above a local cutoff. -/
theorem lift_of_phases (red : IsCoprime A (v:ℤ)) (hp : ∀ p∈P,p.Prime) (r : ℕ → ℤ)
    (halign : ∀p∈P, p∈F ↔ (¬p∣v) ∧ (p:ℤ)∣v*r p-A) (M : ℕ) :
    ∃ b:ℤ, ∃ L : Lift (max M (P.sup id)) v A b P F, Data v A b P F ∧ ∀p∈P,Int.ModEq p L.c (r p) := by
  obtain ⟨b,hb⟩ := Erdos970.Masked23.crt_translate P hp r
  have h := data_of_phases red hp r hb halign
  obtain ⟨L⟩ := lift_exists (M:=max M (P.sup id)) h (fun p hp ↦ le_trans (b:=P.sup id) (le_sup (f:=id) hp) (le_max_right ..))
  exact ⟨b,L,h,fun p hp ↦ (L.phase p hp).trans (hb p hp)⟩

#print axioms lift_of_phases
#print axioms off_unit
#print axioms clipped_join
#print axioms full_join_of_period_or_far
end
end Erdos970.CRT23
