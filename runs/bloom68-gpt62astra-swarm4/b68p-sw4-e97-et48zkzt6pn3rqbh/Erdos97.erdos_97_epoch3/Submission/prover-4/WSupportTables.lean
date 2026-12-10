import Submission.WData

/-! # Integer certificates for strict support

Each record contains the vertex index, the two integer center coordinates (scaled by
`10¹⁴`), and a short integer normal. To generate a normal, take the incoming and outgoing
center edge vectors `d` and `e`, and rotate `‖e‖₁ d + ‖d‖₁ e` clockwise by 90 degrees.
Scale to maximum absolute component 10000, round to nearest integers and divide by their
gcd. None of these construction steps or the given center coordinates are trusted:
`rowOK` checks the coordinates against `WData`, bounds the coefficient masses, and tests
every other vertex. The six-row blocks keep the reduction cache of each kernel check small.
-/

namespace E97Cert.SupportCert

-- Complete each kernel reduction before starting the next block.
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private structure Sample where
  idx : Fin 168
  cx : ℤ
  cy : ℤ
  a : ℤ
  b : ℤ

private def block00 : List Sample := [
  ⟨0, -115073068394224, -784714879302, -5000, -59⟩,
  ⟨1, -115059994962180, -1556035912332, -2500, -59⟩,
  ⟨2, -115037369869972, -2301716951602, -10000, -347⟩,
  ⟨3, -115009695753132, -3010739974426, -10000, -451⟩,
  ⟨4, -114975744550996, -3673997666540, -2000, -111⟩,
  ⟨5, -114939163504094, -4286018501818, -10000, -643⟩]

private def block01 : List Sample := [
  ⟨6, -114900864722842, -4842679152596, -5000, -363⟩,
  ⟨7, -114862632149406, -5342777784648, -25, -2⟩,
  ⟨8, -114825476925104, -5787000092710, -1000, -87⟩,
  ⟨9, -114790151000170, -6177915467516, -10000, -921⟩,
  ⟨10, -114758169669256, -6518528476090, -5000, -487⟩,
  ⟨11, -114728467107472, -6812989606880, -10000, -1029⟩]

private def block02 : List Sample := [
  ⟨12, -114701844911000, -7066527859412, -500, -53⟩,
  ⟨13, -114678631781892, -7283332262838, -2000, -219⟩,
  ⟨14, -114657986417512, -7467813710336, -2500, -283⟩,
  ⟨15, -114640050656358, -7624478104798, -2500, -289⟩,
  ⟨16, -114624582444950, -7757060022224, -5000, -591⟩,
  ⟨17, -114611184351522, -7869041081422, -1000, -643⟩]

private def block03 : List Sample := [
  ⟨18, -42562108342847, -42422941248971, -4341, -10000⟩,
  ⟨19, -42530488742033, -42435313353213, -1949, -5000⟩,
  ⟨20, -42492527163729, -42450054787293, -3883, -10000⟩,
  ⟨21, -42488339499241, -42451680516681, -3821, -10000⟩,
  ⟨22, -42481085330632, -42454408142212, -1873, -5000⟩,
  ⟨23, -42476452765455, -42456137088575, -3699, -10000⟩]

private def block04 : List Sample := [
  ⟨24, -42472298082262, -42457659822286, -3627, -10000⟩,
  ⟨25, -42468415653843, -42459053356271, -1767, -5000⟩,
  ⟨26, -42464934918055, -42460264407539, -3433, -10000⟩,
  ⟨27, -42461445962638, -42461445962638, -3333, -10000⟩,
  ⟨28, -42457929152281, -42462599662797, -647, -2000⟩,
  ⟨29, -42454372207485, -42463734505057, -1569, -5000⟩]

private def block05 : List Sample := [
  ⟨30, -42450340692298, -42464978952274, -763, -2500⟩,
  ⟨31, -42445979250135, -42466294927015, -2987, -10000⟩,
  ⟨32, -42441069548002, -42467746736422, -589, -2000⟩,
  ⟨33, -42433351025401, -42470010007961, -2879, -10000⟩,
  ⟨34, -42428818599075, -42471290975511, -1413, -5000⟩,
  ⟨35, -42387725658803, -42482901047623, -2813, -10000⟩]

private def block06 : List Sample := [
  ⟨36, -42353357702033, -42492524795909, -1229, -5000⟩,
  ⟨37, 45502030553628, -61240112716472, 69, -2500⟩,
  ⟨38, 45676701189139, -61190821233587, 707, -2500⟩,
  ⟨39, 45883308170982, -61132264380578, 2839, -10000⟩,
  ⟨40, 46127272643252, -61062900063924, 2849, -10000⟩,
  ⟨41, 46414317496689, -60980982022365, 179, -625⟩]

private def block07 : List Sample := [
  ⟨42, 46751130666382, -60884186385206, 1439, -5000⟩,
  ⟨43, 47144749143416, -60770728357176, 2891, -10000⟩,
  ⟨44, 47601292120493, -60638349072673, 1457, -5000⟩,
  ⟨45, 48128202298811, -60484033233843, 367, -1250⟩,
  ⟨46, 48732238323487, -60306238508907, 1479, -5000⟩,
  ⟨47, 49417149397731, -60102704967027, 2987, -10000⟩]

private def block08 : List Sample := [
  ⟨48, 50186413632527, -59871771937719, 1509, -5000⟩,
  ⟨49, 51040553999320, -59612591002956, 1527, -5000⟩,
  ⟨50, 51976875775688, -59324871108768, 3091, -10000⟩,
  ⟨51, 52988737914927, -59010217863779, 196, -625⟩,
  ⟨52, 54066109507583, -58669543410787, 3181, -10000⟩,
  ⟨53, 55195943612592, -58308015437256, 3229, -10000⟩]

private def block09 : List Sample := [
  ⟨54, 56359461878159, -57928891636763, 3281, -10000⟩,
  ⟨55, 57539153477791, -57539153477791, 3333, -10000⟩,
  ⟨56, 58713606516065, -57144176757461, 1693, -5000⟩,
  ⟨57, 59864051349588, -56751979524924, 3439, -10000⟩,
  ⟨58, 60971260362389, -56367826459185, 3489, -10000⟩,
  ⟨59, 62020957838205, -55999477889353, 3537, -10000⟩]

private def block10 : List Sample := [
  ⟨60, 62998868775308, -55650873442228, 717, -2000⟩,
  ⟨61, 63898609504774, -55326572501138, 29, -80⟩,
  ⟨62, 64714451090315, -55029092785123, 229, -625⟩,
  ⟨63, 65445482751675, -54759927182379, 3699, -10000⟩,
  ⟨64, 66093238601617, -54519238416197, 933, -2500⟩,
  ⟨65, 66661948701359, -54306117766327, 939, -2500⟩]

private def block11 : List Sample := [
  ⟨66, 67156877548763, -54119820596583, 3781, -10000⟩,
  ⟨67, 67583717964056, -53957738750296, 3807, -10000⟩,
  ⟨68, 67950714244618, -53817658525794, 1911, -5000⟩,
  ⟨69, 68264314285203, -53697649759527, 1919, -5000⟩,
  ⟨70, 68530713774260, -53595086353588, 241, -625⟩,
  ⟨71, 68756742485376, -53507786275780, 967, -2500⟩]

private def block12 : List Sample := [
  ⟨72, 68947881255811, -53433761211363, 97, -250⟩,
  ⟨73, 69109153797894, -53371071635050, 5000, -4513⟩,
  ⟨74, 84915466044880, -69583546938, 10000, -2047⟩,
  ⟨75, 84918214400836, -47587694410, 10000, -1219⟩,
  ⟨76, 84921345762804, -21236188218, 10000, -1187⟩,
  ⟨77, 84921690524642, -18329491280, 10000, -1057⟩]

private def block13 : List Sample := [
  ⟨78, 84922154878634, -13338594210, 10000, -901⟩,
  ⟨79, 84922432015590, -10157838440, 10000, -799⟩,
  ⟨80, 84922638774560, -7319129988, 5000, -323⟩,
  ⟨81, 84922787861328, -4681148786, 2500, -111⟩,
  ⟨82, 84922864070336, -2335255258, 10000, -221⟩,
  ⟨83, 84922891925276, 0, 1, 0⟩]

private def block14 : List Sample := [
  ⟨84, 84922864070336, 2335255258, 10000, 221⟩,
  ⟨85, 84922787861328, 4681148786, 2500, 111⟩,
  ⟨86, 84922638774560, 7319129988, 5000, 323⟩,
  ⟨87, 84922432015590, 10157838440, 10000, 799⟩,
  ⟨88, 84922154878634, 13338594210, 10000, 901⟩,
  ⟨89, 84921690524642, 18329491280, 10000, 1057⟩]

private def block15 : List Sample := [
  ⟨90, 84921345762804, 21236188218, 10000, 1187⟩,
  ⟨91, 84918214400836, 47587694410, 10000, 1219⟩,
  ⟨92, 84915466044880, 69583546938, 10000, 2047⟩,
  ⟨93, 69109153797894, 53371071635050, 5000, 4513⟩,
  ⟨94, 68947881255811, 53433761211363, 97, 250⟩,
  ⟨95, 68756742485376, 53507786275780, 967, 2500⟩]

private def block16 : List Sample := [
  ⟨96, 68530713774260, 53595086353588, 241, 625⟩,
  ⟨97, 68264314285203, 53697649759527, 1919, 5000⟩,
  ⟨98, 67950714244618, 53817658525794, 1911, 5000⟩,
  ⟨99, 67583717964056, 53957738750296, 3807, 10000⟩,
  ⟨100, 67156877548763, 54119820596583, 3781, 10000⟩,
  ⟨101, 66661948701359, 54306117766327, 939, 2500⟩]

private def block17 : List Sample := [
  ⟨102, 66093238601617, 54519238416197, 933, 2500⟩,
  ⟨103, 65445482751675, 54759927182379, 3699, 10000⟩,
  ⟨104, 64714451090315, 55029092785123, 229, 625⟩,
  ⟨105, 63898609504774, 55326572501138, 29, 80⟩,
  ⟨106, 62998868775308, 55650873442228, 717, 2000⟩,
  ⟨107, 62020957838205, 55999477889353, 3537, 10000⟩]

private def block18 : List Sample := [
  ⟨108, 60971260362389, 56367826459185, 3489, 10000⟩,
  ⟨109, 59864051349588, 56751979524924, 3439, 10000⟩,
  ⟨110, 58713606516065, 57144176757461, 1693, 5000⟩,
  ⟨111, 57539153477791, 57539153477791, 3333, 10000⟩,
  ⟨112, 56359461878159, 57928891636763, 3281, 10000⟩,
  ⟨113, 55195943612592, 58308015437256, 3229, 10000⟩]

private def block19 : List Sample := [
  ⟨114, 54066109507583, 58669543410787, 3181, 10000⟩,
  ⟨115, 52988737914927, 59010217863779, 196, 625⟩,
  ⟨116, 51976875775688, 59324871108768, 3091, 10000⟩,
  ⟨117, 51040553999320, 59612591002956, 1527, 5000⟩,
  ⟨118, 50186413632527, 59871771937719, 1509, 5000⟩,
  ⟨119, 49417149397731, 60102704967027, 2987, 10000⟩]

private def block20 : List Sample := [
  ⟨120, 48732238323487, 60306238508907, 1479, 5000⟩,
  ⟨121, 48128202298811, 60484033233843, 367, 1250⟩,
  ⟨122, 47601292120493, 60638349072673, 1457, 5000⟩,
  ⟨123, 47144749143416, 60770728357176, 2891, 10000⟩,
  ⟨124, 46751130666382, 60884186385206, 1439, 5000⟩,
  ⟨125, 46414317496689, 60980982022365, 179, 625⟩]

private def block21 : List Sample := [
  ⟨126, 46127272643252, 61062900063924, 2849, 10000⟩,
  ⟨127, 45883308170982, 61132264380578, 2839, 10000⟩,
  ⟨128, 45676701189139, 61190821233587, 707, 2500⟩,
  ⟨129, 45502030553628, 61240112716472, 69, 2500⟩,
  ⟨130, -42353357702033, 42492524795909, -1229, 5000⟩,
  ⟨131, -42387725658803, 42482901047623, -2813, 10000⟩]

private def block22 : List Sample := [
  ⟨132, -42428818599075, 42471290975511, -1413, 5000⟩,
  ⟨133, -42433351025401, 42470010007961, -2879, 10000⟩,
  ⟨134, -42441069548002, 42467746736422, -589, 2000⟩,
  ⟨135, -42445979250135, 42466294927015, -2987, 10000⟩,
  ⟨136, -42450340692298, 42464978952274, -763, 2500⟩,
  ⟨137, -42454372207485, 42463734505057, -1569, 5000⟩]

private def block23 : List Sample := [
  ⟨138, -42457929152281, 42462599662797, -647, 2000⟩,
  ⟨139, -42461445962638, 42461445962638, -3333, 10000⟩,
  ⟨140, -42464934918055, 42460264407539, -3433, 10000⟩,
  ⟨141, -42468415653843, 42459053356271, -1767, 5000⟩,
  ⟨142, -42472298082262, 42457659822286, -3627, 10000⟩,
  ⟨143, -42476452765455, 42456137088575, -3699, 10000⟩]

private def block24 : List Sample := [
  ⟨144, -42481085330632, 42454408142212, -1873, 5000⟩,
  ⟨145, -42488339499241, 42451680516681, -3821, 10000⟩,
  ⟨146, -42492527163729, 42450054787293, -3883, 10000⟩,
  ⟨147, -42530488742033, 42435313353213, -1949, 5000⟩,
  ⟨148, -42562108342847, 42422941248971, -4341, 10000⟩,
  ⟨149, -114611184351522, 7869041081422, -1000, 643⟩]

private def block25 : List Sample := [
  ⟨150, -114624582444950, 7757060022224, -5000, 591⟩,
  ⟨151, -114640050656358, 7624478104798, -2500, 289⟩,
  ⟨152, -114657986417512, 7467813710336, -2500, 283⟩,
  ⟨153, -114678631781892, 7283332262838, -2000, 219⟩,
  ⟨154, -114701844911000, 7066527859412, -500, 53⟩,
  ⟨155, -114728467107472, 6812989606880, -10000, 1029⟩]

private def block26 : List Sample := [
  ⟨156, -114758169669256, 6518528476090, -5000, 487⟩,
  ⟨157, -114790151000170, 6177915467516, -10000, 921⟩,
  ⟨158, -114825476925104, 5787000092710, -1000, 87⟩,
  ⟨159, -114862632149406, 5342777784648, -25, 2⟩,
  ⟨160, -114900864722842, 4842679152596, -5000, 363⟩,
  ⟨161, -114939163504094, 4286018501818, -10000, 643⟩]

private def block27 : List Sample := [
  ⟨162, -114975744550996, 3673997666540, -2000, 111⟩,
  ⟨163, -115009695753132, 3010739974426, -10000, 451⟩,
  ⟨164, -115037369869972, 2301716951602, -10000, 347⟩,
  ⟨165, -115059994962180, 1556035912332, -2500, 59⟩,
  ⟨166, -115073068394224, 784714879302, -5000, 59⟩,
  ⟨167, -115078306955582, 0, -1, 0⟩]

private def samples : List Sample :=
  [block00, block01, block02, block03, block04, block05, block06,
   block07, block08, block09, block10, block11, block12, block13,
   block14, block15, block16, block17, block18, block19, block20,
   block21, block22, block23, block24, block25, block26, block27].flatten

/-- Projection of the scaled center, computed using the actual sparse coordinate rows. -/
def centerScore (a b : ℤ) (i : Fin 168) : ℤ :=
  a * evalInt centerInt (xrow i) + b * evalInt centerInt (yrow i)

/-- Allowance in one scaled projection when each coordinate can move by 40. -/
def allowance (a b : ℤ) : ℤ := 40 * (|a| + |b|)

private def score (p q : Sample) : ℤ := p.a * q.cx + p.b * q.cy

private def Correct (p : Sample) : Prop :=
  p.cx = evalInt centerInt (xrow p.idx) ∧ p.cy = evalInt centerInt (yrow p.idx) ∧
    massInt (xrow p.idx) ≤ 4 ∧ massInt (yrow p.idx) ≤ 4

private instance (p : Sample) : Decidable (Correct p) := by unfold Correct; infer_instance

private def rowOK (p : Sample) : Bool :=
  decide (Correct p) && samples.all fun q => decide (q.idx = p.idx ∨
    score p q + allowance p.a p.b < score p p - allowance p.a p.b)

private theorem ok00 : block00.all rowOK = true := by decide +kernel
private theorem ok01 : block01.all rowOK = true := by decide +kernel
private theorem ok02 : block02.all rowOK = true := by decide +kernel
private theorem ok03 : block03.all rowOK = true := by decide +kernel
private theorem ok04 : block04.all rowOK = true := by decide +kernel
private theorem ok05 : block05.all rowOK = true := by decide +kernel
private theorem ok06 : block06.all rowOK = true := by decide +kernel
private theorem ok07 : block07.all rowOK = true := by decide +kernel
private theorem ok08 : block08.all rowOK = true := by decide +kernel
private theorem ok09 : block09.all rowOK = true := by decide +kernel
private theorem ok10 : block10.all rowOK = true := by decide +kernel
private theorem ok11 : block11.all rowOK = true := by decide +kernel
private theorem ok12 : block12.all rowOK = true := by decide +kernel
private theorem ok13 : block13.all rowOK = true := by decide +kernel
private theorem ok14 : block14.all rowOK = true := by decide +kernel
private theorem ok15 : block15.all rowOK = true := by decide +kernel
private theorem ok16 : block16.all rowOK = true := by decide +kernel
private theorem ok17 : block17.all rowOK = true := by decide +kernel
private theorem ok18 : block18.all rowOK = true := by decide +kernel
private theorem ok19 : block19.all rowOK = true := by decide +kernel
private theorem ok20 : block20.all rowOK = true := by decide +kernel
private theorem ok21 : block21.all rowOK = true := by decide +kernel
private theorem ok22 : block22.all rowOK = true := by decide +kernel
private theorem ok23 : block23.all rowOK = true := by decide +kernel
private theorem ok24 : block24.all rowOK = true := by decide +kernel
private theorem ok25 : block25.all rowOK = true := by decide +kernel
private theorem ok26 : block26.all rowOK = true := by decide +kernel
private theorem ok27 : block27.all rowOK = true := by decide +kernel

private theorem allOK : samples.all rowOK = true := by
  simp only [samples, List.all_flatten, List.all_cons, List.all_nil,
    ok00, ok01, ok02, ok03, ok04, ok05, ok06, ok07, ok08, ok09,
    ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19,
    ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, Bool.true_and]

private theorem checked (p : Sample) (hp : p ∈ samples) : Correct p ∧
    ∀ q ∈ samples, q.idx = p.idx ∨
      score p q + allowance p.a p.b < score p p - allowance p.a p.b := by
  simpa only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using
    List.all_eq_true.mp allOK p hp

private theorem indices : samples.map Sample.idx = List.finRange 168 := by decide +kernel

private theorem cover (i : Fin 168) : ∃ p ∈ samples, p.idx = i := by
  apply List.mem_map.mp
  rw [indices]
  exact List.mem_finRange i

theorem mass_bound (i : Fin 168) : massInt (xrow i) ≤ 4 ∧ massInt (yrow i) ≤ 4 := by
  obtain ⟨p,hp,rfl⟩ := cover i
  exact (checked p hp).1.2.2

/-- A uniform integer gap greater than the two possible projection errors. -/
theorem center_gap (i : Fin 168) : ∃ a b : ℤ, ∀ j : Fin 168, j ≠ i →
    centerScore a b j + allowance a b < centerScore a b i - allowance a b := by
  obtain ⟨p,hp,rfl⟩ := cover i
  obtain ⟨⟨hpx,hpy,_⟩,h⟩ := checked p hp
  refine ⟨p.a, p.b, ?_⟩
  intro j hj
  obtain ⟨q,hq,rfl⟩ := cover j
  obtain ⟨hqx,hqy,_⟩ := (checked q hq).1
  simpa only [score, centerScore, hqx, hqy, hpx, hpy] using (h q hq).resolve_left hj

end E97Cert.SupportCert
