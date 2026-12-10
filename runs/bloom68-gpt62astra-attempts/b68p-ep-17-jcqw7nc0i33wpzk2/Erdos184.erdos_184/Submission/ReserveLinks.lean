import Submission.Counting

/-!
# Sampling both endpoints of a thick pair

It suffices to test ordinary vertex neighborhoods. First sum the test
inequalities for vertices of `U` looking into `V`. The retained endpoint is
now in `R ∩ V`. Sum the tests in the other direction only over those retained
vertices. The two applications of the test use the *same* sample, even when
the edges of the thick pair have very uneven degrees.
-/

namespace EG184.Reserve

/-- Counting real (unordered) crossing edges by their endpoint in `A` is exact
when `A` and `B` are disjoint. -/
theorem card_between {A B : Finset ℕ} (F : Finset Edge) (hd : Disjoint A B) :
    (between F A B).card = ∑ a ∈ A, (N F B a).card := by
  classical
  let D := A.sigma (N F B)
  let f := fun t : (Σ _ : ℕ, ℕ) => ed t.1 t.2
  have hAB := Finset.disjoint_iff_ne.mp hd
  have him : D.image f = between F A B := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hab
      obtain ⟨hb, he⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨he, ⟨a, ha, Sym2.mem_mk_left ..⟩, ⟨b, hb, Sym2.mem_mk_right ..⟩⟩
    · intro he
      obtain ⟨he, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ := Finset.mem_filter.mp he
      obtain rfl := (Sym2.mem_and_mem_iff (hAB a ha b hb)).mp ⟨hae,hbe⟩
      exact Finset.mem_image.mpr ⟨⟨a,b⟩, Finset.mem_sigma.mpr ⟨ha, Finset.mem_filter.mpr ⟨hb,he⟩⟩, rfl⟩
  have hinj : Set.InjOn f D := by
    intro ⟨a,b⟩ ht ⟨c,d⟩ hu he
    obtain ⟨ha,hb⟩ := Finset.mem_sigma.mp ht
    obtain ⟨_,hd⟩ := Finset.mem_sigma.mp hu
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨he,_⟩
    · rfl
    · exact False.elim (hAB a ha d (Finset.mem_filter.mp hd).1 he)
  rw [← him, Finset.card_image_of_injOn hinj, Finset.card_sigma]

theorem between_comm (F : Finset Edge) (A B : Finset ℕ) : between F A B = between F B A := by
  ext e
  simp only [between, Finset.mem_filter]; tauto

/-- For disjoint classes the restricted crossing edges are precisely the
original crossing edges with *both* endpoints in the reserve. -/
theorem between_inter_eq_inside (F : Finset Edge) {U V : Finset ℕ} (hd : Disjoint U V) (R : Finset ℕ) :
    between F (R ∩ U) (R ∩ V) = inside (between F U V) R := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨heF, ⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩ := Finset.mem_filter.mp he
    obtain ⟨huR, huU⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvR, hvV⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heF, ⟨u,huU,hue⟩, ⟨v,hvV,hve⟩⟩, ?_⟩
    have heq := (Sym2.mem_and_mem_iff (Finset.disjoint_iff_ne.mp hd u huU v hvV)).mp ⟨hue,hve⟩
    intro w hw
    rcases Sym2.mem_iff.mp (heq ▸ hw) with rfl | rfl <;> assumption
  · intro he
    obtain ⟨heUV, hR⟩ := Finset.mem_filter.mp he
    obtain ⟨heF, ⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩ := Finset.mem_filter.mp heUV
    exact Finset.mem_filter.mpr ⟨heF, ⟨u, Finset.mem_inter.mpr ⟨hR u hue, hu⟩, hue⟩,
      ⟨v, Finset.mem_inter.mpr ⟨hR v hve, hv⟩, hve⟩⟩

theorem inter_N (F : Finset Edge) (R A : Finset ℕ) (x : ℕ) :
    R ∩ N F A x = N F (R ∩ A) x := by
  ext y
  simp only [N, Finset.mem_inter, Finset.mem_filter]; tauto

/-- An additive-error neighborhood guarantee gives a one-sided edge count. -/
private theorem sample_right {F : Finset Edge} {A B R : Finset ℕ} {p d : ℕ} (hd : Disjoint A B)
    (h : ∀ a ∈ A, (N F B a).card ≤ p * (R ∩ N F B a).card + d) :
    (between F A B).card ≤ p * (between F A (R ∩ B)).card + A.card * d := calc
  _ = ∑ a ∈ A, (N F B a).card := card_between F hd
  _ ≤ ∑ a ∈ A, (p * (N F (R ∩ B) a).card + d) :=
    Finset.sum_le_sum fun a ha => by simpa only [inter_N] using h a ha
  _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, card_between F (hd.mono_right Finset.inter_subset_right)]; simp

/-- Both-endpoint sample inequality, with all errors charged before division. -/
theorem sample_between {F : Finset Edge} {U V R : Finset ℕ} {p d m : ℕ} (hd : Disjoint U V)
    (hu : U.card ≤ m) (hv : V.card ≤ m)
    (hUV : ∀ x ∈ U, (N F V x).card ≤ p * (R ∩ N F V x).card + d)
    (hVU : ∀ y ∈ V, (N F U y).card ≤ p * (R ∩ N F U y).card + d) :
    (between F U V).card ≤ p^2 * (between F (R ∩ U) (R ∩ V)).card + (p+1)*m*d := by
  have h1 := sample_right hd hUV
  have h2 := sample_right (hd.symm.mono_left (Finset.inter_subset_right (s₁ := R)))
    (fun y hy => hVU y (Finset.mem_inter.mp hy).2)
  rw [between_comm F (R ∩ V) U, between_comm F (R ∩ V) (R ∩ U)] at h2
  have hv' : (R ∩ V).card ≤ m := (Finset.card_le_card Finset.inter_subset_right).trans hv
  calc
    _ ≤ p * (between F U (R ∩ V)).card + U.card * d := h1
    _ ≤ p * (p * (between F (R ∩ U) (R ∩ V)).card + (R ∩ V).card * d) + U.card * d := by gcongr
    _ ≤ p * (p * (between F (R ∩ U) (R ∩ V)).card + m * d) + m * d := by gcongr
    _ = _ := by ring

/-- At the prescribed thickness the total additive error is less than half
the pair's edge count; the full `p^50` scale is retained. -/
theorem thick_supply {m p e l : ℕ} (hp : 2 ≤ p) (hthick : m^2 / p^48 < e)
    (hinc : e ≤ p^2*l + (p+1)*m*(m/p^64)) : m^2 ≤ (2*p^50)*l := by
  have hp0 : 0 < p := by omega
  have hcoef : 2*(p+1)*p^48 ≤ p^64 := calc
    _ ≤ 2*(2*p)*p^48 := by gcongr; omega
    _ = (2^2)*p^49 := by ring
    _ ≤ p^2*p^49 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp 2)
    _ = p^51 := (pow_add p 2 49).symm
    _ ≤ p^64 := Nat.pow_le_pow_right hp0 (by decide)
  have herr : 2*((p+1)*m*(m/p^64)) ≤ m^2/p^48 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp0 48)).mpr
    calc
      _ = m*((m/p^64)*(2*(p+1)*p^48)) := by ring
      _ ≤ m*((m/p^64)*p^64) := by gcongr
      _ ≤ m*m := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = _ := (pow_two _).symm
  have he : e ≤ 2*(p^2*l) := by omega
  calc
    m^2 ≤ e * p^48 := ((Nat.div_lt_iff_lt_mul (pow_pos hp0 48)).mp hthick).le
    _ ≤ (2*(p^2*l))*p^48 := Nat.mul_le_mul_right _ he
    _ = _ := by ring

end EG184.Reserve
