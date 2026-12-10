import Submission.Proof.Coherent128Charts
import Submission.Proof.Coherent128Schedule

/-! # Dense matched private owners and the numerical columns for a veto rerun -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Owners128 Supply126 Surplus127 Group127 LinePack125
open scoped Classical Topology
noncomputable section

structure Cohort (z : Square) (f : ℚ) (K d : ℝ) (P : ℕ) (O : Finset ℕ) : Prop where
  dyad : ∃ j : ℕ, P=2^j
  lower : (z.N:ℝ)^v₀ ≤ P
  upper : 2*(P:ℝ) ≤ (z.N:ℝ)^w₀
  count : d*P/z.L ≤ O.card
  rows : ∀ p ∈ O, P≤p ∧ p<2*P ∧ SharpRow z.x z.n z.a K p ∧ Hit z f p

/-- All congruences for the column tests are at the actual square's offset. -/
structure Columns (z : Square) (s : Params) (F : Family) (P : ℕ) (O : Finset ℕ) (K : ℝ) (f : ℚ) : Prop where
  rank : F.r=s.r
  X : F.X=sqrt ((z.N:ℝ)/P)
  W : F.W=z.L^s.A
  Z : F.Z=⌊F.X/z.L^10⌋₊
  targets : F.Q ⊆ fullBank z.L s.M (2*s.M)
  slots : F.S ⊆ fullBank z.L s.α (s.α*s.B)
  defect : ∀ t ∈ F.D, z.L^s.α ≤ (t:ℝ)
  cap : F.cap≤z.x
  mode : 2*⌊F.W^4⌋₊≤P
  qhit : ∀ q ∈ F.Q, q≤z.x ∧ Hit z f q
  shit : ∀ q ∈ F.S, q≤z.x ∧ Hit z f q
  poles : ∀ t ∈ F.P, t=1 ∨ t.Prime ∧ t≤z.x
  rich : ∀ p ∈ O, F.cap<p ∧ 2*⌊F.W^4⌋₊<p ∧ Rich F z.N p z.L K z.digit

abbrev slotBank (z : Square) (s : Params) (i : ℕ) := fullBank z.L (s.α*2^i) (s.α*2^(i+1))
abbrev targetBank (z : Square) (s : Params) := fullBank z.L s.M (2*s.M)

def InMasks (z : Square) (s : Params) (f : ℚ) :=
  recip (bad z f (targetBank z s)) ≤ 1/10 ∧ ∀ i<s.s, recip (bad z f (slotBank z s i)) ≤ 1/10

/-- In the planted case every column has an actual designated prime from
`D`; in the ordinary case the common factor is the sentinel one. -/
def PoleCase (D U : Finset ℕ) (ε : ℝ) :=
  (D=∅ ∧ U={1}) ∨ (U=D ∧ ε/2 ≤ recip D ∧ recip D ≤ 2*ε)

/-- Physical supply for both choices of pole. No sifting, gain, ceiling,
owner-site or taper premise on the constructed family is left over. -/
theorem make_columns {s : Params} (hs : Ready s) {K ε : ℝ} (ep : 0<ε) (small : ε≤1/2000)
    (amp : K+12≤ε*s.A/2048) : ∀ᶠ z in large, ∀ (P : ℕ) (O : Finset ℕ) (f : ℚ) (d : ℝ),
      Cohort z f K d P O → InMasks z s f → ∀ (D U : Finset ℕ), PoleCase D U ε →
      (∀ t ∈ D, t.Prime ∧ z.L^(2*s.M)<(t:ℝ) ∧ (t:ℝ)≤(z.N:ℝ)^u₀) →
      ∃ F : Family, F.P=U ∧ F.D=D ∧ Columns z s F P O K f := by
  have ap : 0<s.A := by linarith only [hs.height]
  have al : 0<s.α := by linarith only [hs.height,hs.floorExp]
  have mp := al.trans_le hs.sep
  have width : 40*(s.r:ℝ) ≤ log s.B := by
    rw [Params.B,log_pow]; linarith only [hs.width,Nat.cast_nonneg (α:=ℝ) s.r]
  have hslots : 32*(s.r:ℝ)≤(s.s:ℝ)/2 := by
    have h := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) s.s)
    linarith only [hs.width,h,Nat.cast_nonneg (α:=ℝ) s.s]
  obtain ⟨C,_,plant⟩ := cofactor (x:=(1-w₀)/2) (u:=u₀) ap mp al hs.rank hs.width hs.span (by norm_num [u₀]) (by norm_num [u₀,w₀]) ep small
  obtain ⟨B,_,plain⟩ := extraction (x:=(1-w₀)/2) (u:=0) ap mp al width (by positivity : 0<s.B) hs.rank hs.span le_rfl (by norm_num [w₀])
  have rate : K+12 ≤ (ε/4)*s.A/512 := by linarith only [amp]
  filter_upwards [area_grows.eventually plant,area_grows.eventually plain,area_grows.eventually (row_margins ap rate (max C B)),
    log_grows.eventually (matched_bands al s.s),log_grows.eventually (target_bank mp),area_grows.eventually (below_owner s.A (v:=v₀) (w:=w₀) (by norm_num [v₀]) (by norm_num [w₀])),
    area_grows.eventually (log_power_gap (4*s.A) (show 0<v₀ by norm_num [v₀])),area_grows.eventually (log_power_gap (2*s.M) (by norm_num : (0:ℝ)<1/2)),
    area_grows.eventually_gt_atTop 1,log_grows.eventually_ge_atTop 1] with z plant plain margins slots targ below modes targets big hl
  intro P O f d c masks D U pc ds
  let L := z.L; let N := (z.N:ℝ); let H := N/P; let X := sqrt H; let W := L^s.A
  let T := targetBank z s; let Q := good z f T
  let V := fun i => good z f (slotBank z s i); let S := (range s.s).biUnion V
  have np : 0<N := zero_lt_one.trans big; have lp : 0<L := zero_lt_one.trans_le hl
  have hi : (P:ℝ)≤N^w₀ := by linarith only [c.upper,Nat.cast_nonneg (α:=ℝ) P]
  have pp := Nat.cast_pos.mp ((rpow_pos_of_pos np v₀).trans_le c.lower)
  have hX : N^((1-w₀)/2) ≤ X := (owner_scale big.le c.lower hi).1
  have vs : ∀ i<s.s, V i ⊆ slotBank z s i := fun _ _ => filter_subset ..
  obtain ⟨sub,sm⟩ := slots V vs masks.2
  have qt : Q ⊆ T := filter_subset ..
  have qm : 1/2 ≤ recip Q := by
    have low : 3/5≤recip T := targ.1
    have lost : recip (T \ Q)≤1/10 := masks.1
    linarith only [low,lost,reciprocal_split qt]
  have hd := fun t ht => And.intro (ds t ht).1 (ds t ht).2.1
  have poles : U={1} ∨ U⊆D := pc.elim (fun h => Or.inl h.2) fun h => Or.inr h.1.subset
  let bk := physical_banks hl hs.span hd mp.le sub qt poles
  let Z := ⌊X/L^10⌋₊
  have hZ : (Z:ℝ)≤X := (Nat.floor_le (show 0≤X/L^10 by dsimp [X]; positivity)).trans (div_le_self (sqrt_nonneg _) (one_le_pow₀ hl))
  let F : Family := ⟨T,D,S,Q,U,s.r,Z,X,W,bk,hZ,one_le_rpow hl ap.le⟩
  have gain : log H/2-10*log L+(ε/4)*s.A*log L/512 ≤ phiMass F.J ∧ phiMass F.J ≤ log H/2+s.A*log L+max C B := by
    rcases pc with ⟨rfl,rfl⟩ | ⟨rfl,lb,ub⟩
    · have g := plain H ∅ S Q {1} hX (by simp) sub qt (Or.inl rfl) (by simp) (Or.inl (hslots.trans sm)) (by norm_num [recip])
      change _ ≤ phiMass F.J ∧ phiMass F.J ≤ _ at g
      have one : recip ({1}:Finset ℕ)=1 := by norm_num [recip]
      rw [one,mul_one] at g
      have coeff := mul_le_mul_of_nonneg_right (show ε/4≤recip Q by linarith only [qm,small]) (show 0≤ s.A*log L/512 by exact div_nonneg (mul_nonneg ap.le (log_nonneg hl)) (by norm_num))
      exact ⟨by linarith only [g.1,coeff],by linarith only [g.2,le_max_right C B]⟩
    · have g := plant H U Q V hX ds lb ub qt masks.1 vs masks.2
      change _ ≤ phiMass F.J ∧ phiMass F.J ≤ _ at g
      exact ⟨by linarith only [g.1],by linarith only [g.2,le_max_left C B]⟩
  have sq : sqrt N=(z.x:ℝ) := by simp [N,sqrt_sq]
  obtain ⟨bo,bx⟩ := below P c.lower hi
  have cap : (F.cap:ℝ)≤2*X*W := Nat.floor_le (show 0≤2*X*W by dsimp [X,W]; positivity)
  have cx := Nat.cast_le.mp ((cap.trans bx.le).trans_eq sq)
  have cp := Nat.cast_lt.mp (cap.trans_lt bo)
  have weq : W^4=L^(4*s.A) := by rw [←rpow_natCast W 4]; dsimp only [W]; rw [←rpow_mul lp.le]; congr 1; push_cast; ring
  have mode : 2*⌊F.W^4⌋₊<P := by
    have fr := (Nat.floor_le (pow_nonneg (zero_le_one.trans F.hW) 4)).trans_eq weq
    exact_mod_cast (mul_le_mul_of_nonneg_left fr zero_le_two).trans_lt (modes.trans_le c.lower)
  have pre {p : ℕ} (up : (p:ℝ)≤L^(2*s.M)) : p≤z.x := by
    change 2*L^(2*s.M)<N^(1/2:ℝ) at targets
    rw [←sqrt_eq_rpow,sq] at targets
    exact Nat.cast_le.mp (by linarith only [targets,up,rpow_nonneg lp.le (2*s.M)] : (p:ℝ)≤z.x)
  have pm : (P:ℝ)≤ sqrt N := by rw [sqrt_eq_rpow]; exact hi.trans (rpow_le_rpow_of_exponent_le big.le (by norm_num [w₀]))
  refine ⟨F,rfl,rfl,rfl,rfl,rfl,rfl,qt,sub,fun t ht => (rpow_le_rpow_of_exponent_le hl (by linarith only [mp,hs.sep] : s.α≤2*s.M)).trans (ds t ht).2.1.le,cx,mode.le,?_,?_,?_,?_⟩
  · intro q hq; exact ⟨pre (mem_band.mp (mem_filter.mp (qt hq)).1).2.2,(mem_filter.mp hq).2⟩
  · intro q hq; obtain ⟨i,_,hq'⟩ := mem_biUnion.mp hq
    exact ⟨pre ((mem_band.mp (mem_filter.mp (sub hq)).1).2.2.trans (rpow_le_rpow_of_exponent_le hl (by linarith only [hs.span,mp]))),(mem_filter.mp hq').2⟩
  · intro t ht; rcases poles with h | h
    · exact Or.inl (mem_singleton.mp (h ▸ ht))
    · have info := ds t (h ht)
      exact Or.inr ⟨info.1,Nat.cast_le.mp ((info.2.2.trans (by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le big.le (by norm_num [u₀]) : N^u₀ ≤ sqrt N)).trans_eq sq)⟩
  · intro p hp; obtain ⟨lo,up,row,_⟩ := c.rows p hp
    obtain ⟨t1,lower,upper,taper⟩ := margins P p (phiMass F.J) pp lo up pm gain.1 gain.2
    exact ⟨cp.trans_le lo,mode.trans_le lo,t1,lower,upper,taper,official_sites z.full row F cx (cp.trans_le lo)⟩

end
end Erdos970.Research.Coherent128
