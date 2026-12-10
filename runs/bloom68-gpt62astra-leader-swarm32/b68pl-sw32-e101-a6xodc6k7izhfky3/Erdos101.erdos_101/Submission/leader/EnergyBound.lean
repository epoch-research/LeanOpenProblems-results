import Submission.ScorePrune
import Submission.SignGain
import Submission.Variance
import Submission.PickChild

/-! # A density bound for systems admitting hereditary signed component splits

The score is edge mass plus the average of eight directed row energies. A
relative minimum-degree pruning never reduces score / capacity. The signed
split has an absolute positive gain in this ratio, and a child with the gain
retains a fixed fraction of the parent edge mass. Thus one can iterate on a
single branch, with no entropy or transcript assumptions.
-/

namespace Erdos101.Packet
open Finset CompGeo Prune1
noncomputable section
universe u v
variable {A : Type v} {E : Type u} [DecidableEq A]

/-- The geometry is only needed on pruned nodes of at least two edges. -/
def Hereditary (v : E → Fin 4 → A) (B : Finset E) (K : ℕ) : Prop :=
  ∀ (S : Fin 4 → Finset A) (T : Finset E) (N : ℕ), T ⊆ B → 2 ≤ T.card →
    (∀ i, (S i).card ≤ N) → Supported v T S →
    (∀ i, ∀ a ∈ S i, N ≤ K * degree v T i a) →
      ∃ c : Fin 4 → A → Fin (4*N+1), Split S T v N K c

omit [DecidableEq A] in
private lemma simple_mono {v : E → Fin 4 → A} {T T' : Finset E} (hp : Simple v T)
    (hT : T' ⊆ T) : Simple v T' := fun i j hij => (hp i j hij).mono (coe_subset.mpr hT)

private theorem advance (v : E → Fin 4 → A) (B : Finset E) (d K : ℕ) (hd : 0 < d)
    (hK : K = (12*d)^5) (hp : Simple v B) (hc : Hereditary v B K)
    (S : Fin 4 → Finset A) (T : Finset E) (hT : T ⊆ B) (hs : Supported v T S)
    (hbig : 4 ≤ T.card) (u : ℝ) (hdu : 1/(d:ℝ) ≤ u) (hv : u * capacity S ≤ score v S T) :
    ∃ S' : Fin 4 → Finset A, ∃ T' ⊆ B, Supported v T' S' ∧
      (u + gainFloor K/16) * capacity S' ≤ score v S' T' ∧ T.card ≤ (4*d*K^2)*T'.card := by
  classical
  let δ : ℝ := 1/(d:ℝ)
  let t := δ/12
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hdd : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht1 : t ≤ 1 := by dsimp [t,δ]; rw [div_le_iff₀ (by norm_num : (0:ℝ)<12)];
                            rw [div_le_iff₀ (by positivity : (0:ℝ)<d)]; linarith
  have hu : 0 ≤ u := hδ.le.trans hdu
  have hk : 0 < K := by rw [hK]; positivity
  have hkt : (K:ℝ) * t^5 = 1 := by
    dsimp [t,δ]; rw [hK]; push_cast; field_simp
  obtain ⟨S₁,T₁,hT₁,hS₁,sup₁,core,sc₁,hsize⟩ := score_prune_core v S T hs (simple_mono hp hT)
    (u:=u) (δ:=δ) (t:=t) ht.le le_rfl hdu hv
  obtain ⟨i,-,hi⟩ := (univ : Finset (Fin 4)).exists_max_image (fun i => (S₁ i).card) univ_nonempty
  let N := (S₁ i).card
  have hmax (j) : (S₁ j).card ≤ N := hi j (mem_univ _)
  have hcnt : 2 ≤ T₁.card := by omega
  have hne : T₁.Nonempty := card_pos.mp (by omega)
  have hN : 0 < N := by obtain ⟨e,he⟩ := hne; exact card_pos.mpr ⟨_,sup₁ e he i⟩
  have subTB := hT₁.trans hT
  have hp' := simple_mono hp subTB
  have hdeg (j) (a) (ha : a ∈ S₁ j) : N ≤ K * degree v T₁ j a := by
    have h := degree_core v sup₁ core hne ht.le ht1 hp' hmax j a ha
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg K : (0:ℝ) ≤ K)
    rw [←mul_assoc,hkt,one_mul] at h'
    exact_mod_cast h'
  obtain ⟨c,sp⟩ := hc S₁ T₁ N subTB hcnt hmax sup₁ hdeg
  have hg := signed_gain v S₁ T₁ c N K sup₁ hp' sp hN hk hmax hdeg
  have hsum := score_split v S₁ T₁ c sup₁ sp
  have hb : score v S₁ T₁ + (gainFloor K / 8)*(N:ℝ)^2 ≤
      ∑ p, score v (subpart S₁ c p) (subedges v T₁ c p) := by rw [hsum]; linarith only [hg]
  have safe p := (score_bounds v (subpart S₁ c p) (subedges v T₁ c p) (sub_support sup₁ sp p)
    (simple_mono hp' (filter_subset ..))).2.1
  obtain ⟨p,-,hnew,hkeep⟩ := pick_child v S₁ T₁ c N K sup₁ hp' sp hN hk hmax u hu sc₁ hb safe
  let T' := subedges v T₁ c p
  refine ⟨subpart S₁ c p,T',(filter_subset ..).trans subTB,sub_support sup₁ sp p,hnew,?_⟩
  have hreal : (T.card:ℝ) ≤ 2*T₁.card := by exact_mod_cast hsize
  have hnon : 0 < 2*(K:ℝ)^2 := by positivity
  have hcut : (u*(T₁.card:ℝ)) ≤ 2*(K:ℝ)^2*(T'.card:ℝ) := by
    change u / (2*(K:ℝ)^2) * T₁.card ≤ T'.card at hkeep
    rw [div_mul_eq_mul_div, div_le_iff₀ hnon] at hkeep; linarith only [hkeep]
  have hcut' := (mul_le_mul_of_nonneg_right hdu (Nat.cast_nonneg T₁.card)).trans hcut
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : (0:ℝ)<d)] at hcut'
  have hr : (T.card:ℝ) ≤ (4*(d:ℝ)*(K:ℝ)^2)*T'.card := by linarith only [hreal,hcut']
  exact_mod_cast hr

private theorem iter_bound (v : E → Fin 4 → A) (B : Finset E) (d K : ℕ) (hd : 0 < d)
    (hK : K = (12*d)^5) (hp : Simple v B) (hc : Hereditary v B K) :
    ∀ (s : ℕ) (S : Fin 4 → Finset A) (T : Finset E), T ⊆ B → Supported v T S →
      4 * (4*d*K^2)^s ≤ T.card → ∀ u : ℝ, 1/(d:ℝ) ≤ u → u * capacity S ≤ score v S T →
        u + s*(gainFloor K/16) ≤ 2 := by
  intro s
  set H := (4*d*K^2) with hH
  have hk : 0 < K := by rw [hK]; positivity
  have hHp : 0 < H := by dsimp [H]; positivity
  have hγ : 0 < gainFloor K/16 := by dsimp [gainFloor]; positivity
  induction s with
  | zero =>
    intro S T hTB hsup hsize u _ hsc
    have hbd := score_bounds v S T hsup (simple_mono hp hTB)
    have hm : (0:ℝ) < T.card := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hsize)
    have hV : 0 < capacity S := hm.trans_le hbd.2.2
    have hUV : u * capacity S ≤ 2 * capacity S := by linarith only [hsc,hbd.2.1,hbd.2.2]
    simpa using (le_of_mul_le_mul_right hUV hV)
  | succ s ih =>
    intro S T hTB hsup hsize u hu hsc
    have hpow : 1 ≤ H^(s+1) := Nat.one_le_pow _ _ hHp
    have hbig : 4 ≤ T.card := (show 4 ≤ 4*H^(s+1) by omega).trans hsize
    obtain ⟨S',T',sub',hs',sc',sz'⟩ := advance v B d K hd hK hp hc S T hTB hsup hbig u hu hsc
    have hnext : 4 * H^s ≤ T'.card := by
      apply Nat.le_of_mul_le_mul_left (b:=T'.card) (a:=4*H^s) (c:=H) _ hHp
      calc H * (4*H^s) = 4 * H^(s+1) := by rw [pow_succ]; ring
           _ ≤ T.card := hsize
           _ ≤ H*T'.card := sz'
    have hy := ih S' T' sub' hs' hnext (u+gainFloor K/16) (by linarith) sc'
    push_cast
    linarith only [hy]

/-- Uniform finite bound for any pair-injective four-slot system having signed
component splits on all its large minimum-degree restrictions. Uses a single
choice `K=(12d)^5` for the minimum-degree trigger. -/
theorem energy_bound (d : ℕ) (hd : 0 < d) : ∃ K N : ℕ, 0 < K ∧ ∀
    {E : Type u} {A : Type v} [Fintype A] [DecidableEq A] (B : Finset E) (v : E → Fin 4 → A),
    N ≤ Fintype.card A → Simple v B → Hereditary v B K → d * B.card < (Fintype.card A)^2 := by
  let K := (12*d)^5
  let H := 4*d*K^2
  let γ := gainFloor K/16
  have hK : 0 < K := by dsimp [K]; positivity
  have hγ : 0 < γ := by dsimp [γ,gainFloor]; positivity
  obtain ⟨s,hs⟩ := exists_nat_gt (2/γ)
  refine ⟨K,d*(4*H^s)+1,hK,?_⟩
  intro E A _ _ B v hn hp hc
  classical
  by_contra! hbad
  let S (_ : Fin 4) : Finset A := univ
  let n := Fintype.card A
  have hsupp : Supported v B S := fun _ _ _ => mem_univ _
  have hV : capacity S = (n:ℝ)^2 := by
    simp only [S,capacity,Fin.prod_univ_four,card_univ]
    rw [show (n:ℝ)*n*n*n=(n^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have hδn : (1/(d:ℝ))*capacity S ≤ B.card := by
    rw [hV,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : (0:ℝ)<d)]
    rw [mul_comm]; exact_mod_cast hbad
  have hinit := hδn.trans (score_bounds v S B hsupp hp).1
  have hn' : d * (4*H^s) + 1 ≤ n := hn
  have hn2 : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have hbig : 4*H^s ≤ B.card := by
    apply Nat.le_of_mul_le_mul_left (c:=d) _ hd
    exact (show d*(4*H^s) ≤ n by omega).trans (hn2.trans hbad)
  have h := iter_bound v B d K hd rfl hp hc s S B (fun _ h => h) hsupp hbig _ le_rfl hinit
  rw [div_lt_iff₀ hγ] at hs
  change 1/(d:ℝ) + s*γ ≤ 2 at h
  linarith only [hs,h,show (0:ℝ)≤1/d by positivity]

end
end Erdos101.Packet
