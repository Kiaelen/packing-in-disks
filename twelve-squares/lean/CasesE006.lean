import Arithmetic

namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem fragment7 : CheckedE 0 73281250000000 := .leaf (by decide +kernel)
private theorem fragment8 : CheckedE 73281250000000 299995117187500 := .leaf (by decide +kernel)
private theorem fragment9 : CheckedE 0 299995117187500 := .cut 73281250000000 fragment7 fragment8
private theorem fragment10 : CheckedE 299995117187500 564568428993223 := .leaf (by decide +kernel)
private theorem fragment11 : CheckedE 564568428993223 678316867003444 := .leaf (by decide +kernel)
private theorem fragment12 : CheckedE 299995117187500 678316867003444 := .cut 564568428993223 fragment10 fragment11
private theorem fragment13 : CheckedE 0 678316867003444 := .cut 299995117187500 fragment9 fragment12
private theorem fragment14 : CheckedE 678316867003444 699019860298514 := .leaf (by decide +kernel)
private theorem fragment15 : CheckedE 699019860298514 796065141369154 := .leaf (by decide +kernel)
private theorem fragment16 : CheckedE 678316867003444 796065141369154 := .cut 699019860298514 fragment14 fragment15
private theorem fragment17 : CheckedE 796065141369154 1192586094493721 := .leaf (by decide +kernel)
private theorem fragment18 : CheckedE 1192586094493721 1463838953540358 := .leaf (by decide +kernel)
private theorem fragment19 : CheckedE 796065141369154 1463838953540358 := .cut 1192586094493721 fragment17 fragment18
private theorem fragment20 : CheckedE 678316867003444 1463838953540358 := .cut 796065141369154 fragment16 fragment19
private theorem fragment21 : CheckedE 0 1463838953540358 := .cut 678316867003444 fragment13 fragment20
private theorem fragment22 : CheckedE 1463838953540358 1583969003909154 := .leaf (by decide +kernel)
private theorem fragment23 : CheckedE 1583969003909154 1694537922339416 := .leaf (by decide +kernel)
private theorem fragment24 : CheckedE 1463838953540358 1694537922339416 := .cut 1583969003909154 fragment22 fragment23
private theorem fragment25 : CheckedE 1694537922339416 1803811111256823 := .leaf (by decide +kernel)
private theorem fragment26 : CheckedE 1803811111256823 1900652340692902 := .leaf (by decide +kernel)
private theorem fragment27 : CheckedE 1694537922339416 1900652340692902 := .cut 1803811111256823 fragment25 fragment26
private theorem fragment28 : CheckedE 1463838953540358 1900652340692902 := .cut 1694537922339416 fragment24 fragment27
private theorem fragment29 : CheckedE 1900652340692902 1966899685634280 := .leaf (by decide +kernel)
private theorem fragment30 : CheckedE 1966899685634280 1993618585498330 := .leaf (by decide +kernel)
private theorem fragment31 : CheckedE 1900652340692902 1993618585498330 := .cut 1966899685634280 fragment29 fragment30
private theorem fragment32 : CheckedE 1993618585498330 1999512268610430 := .leaf (by decide +kernel)
private theorem fragment33 : CheckedE 1999512268610430 2078938857425839 := .leaf (by decide +kernel)
private theorem fragment34 : CheckedE 2078938857425839 2190322237834946 := .leaf (by decide +kernel)
private theorem fragment35 : CheckedE 1999512268610430 2190322237834946 := .cut 2078938857425839 fragment33 fragment34
private theorem fragment36 : CheckedE 1993618585498330 2190322237834946 := .cut 1999512268610430 fragment32 fragment35
private theorem fragment37 : CheckedE 1900652340692902 2190322237834946 := .cut 1993618585498330 fragment31 fragment36
private theorem fragment38 : CheckedE 1463838953540358 2190322237834946 := .cut 1900652340692902 fragment28 fragment37
private theorem fragment39 : CheckedE 0 2190322237834946 := .cut 1463838953540358 fragment21 fragment38
private theorem fragment40 : CheckedE 2190322237834946 2302467028071068 := .leaf (by decide +kernel)
private theorem fragment41 : CheckedE 2302467028071068 2412092941182745 := .leaf (by decide +kernel)
private theorem fragment42 : CheckedE 2190322237834946 2412092941182745 := .cut 2302467028071068 fragment40 fragment41
private theorem fragment43 : CheckedE 2412092941182745 2559081592259240 := .leaf (by decide +kernel)
private theorem fragment44 : CheckedE 2559081592259240 2681739602361645 := .leaf (by decide +kernel)
private theorem fragment45 : CheckedE 2412092941182745 2681739602361645 := .cut 2559081592259240 fragment43 fragment44
private theorem fragment46 : CheckedE 2190322237834946 2681739602361645 := .cut 2412092941182745 fragment42 fragment45
private theorem fragment47 : CheckedE 2681739602361645 2796851270045638 := .leaf (by decide +kernel)
private theorem fragment48 : CheckedE 2796851270045638 2900777770801350 := .leaf (by decide +kernel)
private theorem fragment49 : CheckedE 2681739602361645 2900777770801350 := .cut 2796851270045638 fragment47 fragment48
private theorem fragment50 : CheckedE 2900777770801350 2995062652834608 := .leaf (by decide +kernel)
private theorem fragment51 : CheckedE 2995062652834608 3081751340758739 := .leaf (by decide +kernel)
private theorem fragment52 : CheckedE 3081751340758739 3162725686461306 := .leaf (by decide +kernel)
private theorem fragment53 : CheckedE 2995062652834608 3162725686461306 := .cut 3081751340758739 fragment51 fragment52
private theorem fragment54 : CheckedE 2900777770801350 3162725686461306 := .cut 2995062652834608 fragment50 fragment53
private theorem fragment55 : CheckedE 2681739602361645 3162725686461306 := .cut 2900777770801350 fragment49 fragment54
private theorem fragment56 : CheckedE 2190322237834946 3162725686461306 := .cut 2681739602361645 fragment46 fragment55
private theorem fragment57 : CheckedE 3162725686461306 3227726577249887 := .leaf (by decide +kernel)
private theorem fragment58 : CheckedE 3227726577249887 3291140532228198 := .leaf (by decide +kernel)
private theorem fragment59 : CheckedE 3162725686461306 3291140532228198 := .cut 3227726577249887 fragment57 fragment58
private theorem fragment60 : CheckedE 3291140532228198 3354213884909260 := .leaf (by decide +kernel)
private theorem fragment61 : CheckedE 3354213884909260 3415685765744903 := .leaf (by decide +kernel)
private theorem fragment62 : CheckedE 3291140532228198 3415685765744903 := .cut 3354213884909260 fragment60 fragment61
private theorem fragment63 : CheckedE 3162725686461306 3415685765744903 := .cut 3291140532228198 fragment59 fragment62
private theorem fragment64 : CheckedE 3415685765744903 3475446759272130 := .leaf (by decide +kernel)
private theorem fragment65 : CheckedE 3475446759272130 3533719563995698 := .leaf (by decide +kernel)
private theorem fragment66 : CheckedE 3415685765744903 3533719563995698 := .cut 3475446759272130 fragment64 fragment65
private theorem fragment67 : CheckedE 3533719563995698 3590740413930282 := .leaf (by decide +kernel)
private theorem fragment68 : CheckedE 3590740413930282 3646814628660873 := .leaf (by decide +kernel)
private theorem fragment69 : CheckedE 3646814628660873 3702286483662911 := .leaf (by decide +kernel)
private theorem fragment70 : CheckedE 3590740413930282 3702286483662911 := .cut 3646814628660873 fragment68 fragment69
private theorem fragment71 : CheckedE 3533719563995698 3702286483662911 := .cut 3590740413930282 fragment67 fragment70
private theorem fragment72 : CheckedE 3415685765744903 3702286483662911 := .cut 3533719563995698 fragment66 fragment71
private theorem fragment73 : CheckedE 3162725686461306 3702286483662911 := .cut 3415685765744903 fragment63 fragment72
private theorem fragment74 : CheckedE 2190322237834946 3702286483662911 := .cut 3162725686461306 fragment56 fragment73
theorem treeE6_1 : CheckedE 0 3702286483662911 := .cut 2190322237834946 fragment39 fragment74

end Twelve.Ang
