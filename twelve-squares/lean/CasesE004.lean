import Arithmetic

namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem fragment7 : CheckedE 7391723212734729 7396163377399003 := .leaf (by decide +kernel)
private theorem fragment8 : CheckedE 7396163377399003 7398515710729440 := .leaf (by decide +kernel)
private theorem fragment9 : CheckedE 7391723212734729 7398515710729440 := .cut 7396163377399003 fragment7 fragment8
private theorem fragment10 : CheckedE 7398515710729440 7399566679966426 := .leaf (by decide +kernel)
private theorem fragment11 : CheckedE 7399566679966426 7399922049203052 := .leaf (by decide +kernel)
private theorem fragment12 : CheckedE 7398515710729440 7399922049203052 := .cut 7399566679966426 fragment10 fragment11
private theorem fragment13 : CheckedE 7391723212734729 7399922049203052 := .cut 7398515710729440 fragment9 fragment12
private theorem fragment14 : CheckedE 7399922049203052 7399994667379578 := .leaf (by decide +kernel)
private theorem fragment15 : CheckedE 7399994667379578 7437157019216758 := .leaf (by decide +kernel)
private theorem fragment16 : CheckedE 7399922049203052 7437157019216758 := .cut 7399994667379578 fragment14 fragment15
private theorem fragment17 : CheckedE 7437157019216758 7477803341538673 := .leaf (by decide +kernel)
private theorem fragment18 : CheckedE 7477803341538673 7498305124233270 := .leaf (by decide +kernel)
private theorem fragment19 : CheckedE 7437157019216758 7498305124233270 := .cut 7477803341538673 fragment17 fragment18
private theorem fragment20 : CheckedE 7399922049203052 7498305124233270 := .cut 7437157019216758 fragment16 fragment19
private theorem fragment21 : CheckedE 7391723212734729 7498305124233270 := .cut 7399922049203052 fragment13 fragment20
private theorem fragment22 : CheckedE 7498305124233270 7530519351143040 := .leaf (by decide +kernel)
private theorem fragment23 : CheckedE 7530519351143040 7565627825001733 := .leaf (by decide +kernel)
private theorem fragment24 : CheckedE 7498305124233270 7565627825001733 := .cut 7530519351143040 fragment22 fragment23
private theorem fragment25 : CheckedE 7565627825001733 7595627741629032 := .leaf (by decide +kernel)
private theorem fragment26 : CheckedE 7595627741629032 7620749742125034 := .leaf (by decide +kernel)
private theorem fragment27 : CheckedE 7565627825001733 7620749742125034 := .cut 7595627741629032 fragment25 fragment26
private theorem fragment28 : CheckedE 7498305124233270 7620749742125034 := .cut 7565627825001733 fragment24 fragment27
private theorem fragment29 : CheckedE 7620749742125034 7641333099953300 := .leaf (by decide +kernel)
private theorem fragment30 : CheckedE 7641333099953300 7657805816496524 := .leaf (by decide +kernel)
private theorem fragment31 : CheckedE 7620749742125034 7657805816496524 := .cut 7641333099953300 fragment29 fragment30
private theorem fragment32 : CheckedE 7657805816496524 7670659039658667 := .leaf (by decide +kernel)
private theorem fragment33 : CheckedE 7670659039658667 7680380544872610 := .leaf (by decide +kernel)
private theorem fragment34 : CheckedE 7680380544872610 7687491294291791 := .leaf (by decide +kernel)
private theorem fragment35 : CheckedE 7670659039658667 7687491294291791 := .cut 7680380544872610 fragment33 fragment34
private theorem fragment36 : CheckedE 7657805816496524 7687491294291791 := .cut 7670659039658667 fragment32 fragment35
private theorem fragment37 : CheckedE 7620749742125034 7687491294291791 := .cut 7657805816496524 fragment31 fragment36
private theorem fragment38 : CheckedE 7498305124233270 7687491294291791 := .cut 7620749742125034 fragment28 fragment37
private theorem fragment39 : CheckedE 7391723212734729 7687491294291791 := .cut 7498305124233270 fragment21 fragment38
private theorem fragment40 : CheckedE 7687491294291791 7692477151794691 := .leaf (by decide +kernel)
private theorem fragment41 : CheckedE 7692477151794691 7695800245296378 := .leaf (by decide +kernel)
private theorem fragment42 : CheckedE 7687491294291791 7695800245296378 := .cut 7692477151794691 fragment40 fragment41
private theorem fragment43 : CheckedE 7695800245296378 7697875556130682 := .leaf (by decide +kernel)
private theorem fragment44 : CheckedE 7697875556130682 7699063185182344 := .leaf (by decide +kernel)
private theorem fragment45 : CheckedE 7695800245296378 7699063185182344 := .cut 7697875556130682 fragment43 fragment44
private theorem fragment46 : CheckedE 7687491294291791 7699063185182344 := .cut 7695800245296378 fragment42 fragment45
private theorem fragment47 : CheckedE 7699063185182344 7699662218781155 := .leaf (by decide +kernel)
private theorem fragment48 : CheckedE 7699662218781155 7699912011111906 := .leaf (by decide +kernel)
private theorem fragment49 : CheckedE 7699063185182344 7699912011111906 := .cut 7699662218781155 fragment47 fragment48
private theorem fragment50 : CheckedE 7699912011111906 7699987204945843 := .leaf (by decide +kernel)
private theorem fragment51 : CheckedE 7699987204945843 7699999440465938 := .leaf (by decide +kernel)
private theorem fragment52 : CheckedE 7699999440465938 7754178323446598 := .leaf (by decide +kernel)
private theorem fragment53 : CheckedE 7699987204945843 7754178323446598 := .cut 7699999440465938 fragment51 fragment52
private theorem fragment54 : CheckedE 7699912011111906 7754178323446598 := .cut 7699987204945843 fragment50 fragment53
private theorem fragment55 : CheckedE 7699063185182344 7754178323446598 := .cut 7699912011111906 fragment49 fragment54
private theorem fragment56 : CheckedE 7687491294291791 7754178323446598 := .cut 7699063185182344 fragment46 fragment55
private theorem fragment57 : CheckedE 7754178323446598 7786690944141533 := .leaf (by decide +kernel)
private theorem fragment58 : CheckedE 7786690944141533 7797779843338509 := .leaf (by decide +kernel)
private theorem fragment59 : CheckedE 7754178323446598 7797779843338509 := .cut 7786690944141533 fragment57 fragment58
private theorem fragment60 : CheckedE 7797779843338509 7799872548191844 := .leaf (by decide +kernel)
private theorem fragment61 : CheckedE 7799872548191844 7906011922471928 := .leaf (by decide +kernel)
private theorem fragment62 : CheckedE 7797779843338509 7906011922471928 := .cut 7799872548191844 fragment60 fragment61
private theorem fragment63 : CheckedE 7754178323446598 7906011922471928 := .cut 7797779843338509 fragment59 fragment62
private theorem fragment64 : CheckedE 7906011922471928 8021272649229206 := .leaf (by decide +kernel)
private theorem fragment65 : CheckedE 8021272649229206 8111207532704855 := .leaf (by decide +kernel)
private theorem fragment66 : CheckedE 7906011922471928 8111207532704855 := .cut 8021272649229206 fragment64 fragment65
private theorem fragment67 : CheckedE 8111207532704855 8166538564530692 := .leaf (by decide +kernel)
private theorem fragment68 : CheckedE 8166538564530692 8191353775825627 := .leaf (by decide +kernel)
private theorem fragment69 : CheckedE 8191353775825627 8198799550894344 := .leaf (by decide +kernel)
private theorem fragment70 : CheckedE 8166538564530692 8198799550894344 := .cut 8191353775825627 fragment68 fragment69
private theorem fragment71 : CheckedE 8111207532704855 8198799550894344 := .cut 8166538564530692 fragment67 fragment70
private theorem fragment72 : CheckedE 7906011922471928 8198799550894344 := .cut 8111207532704855 fragment66 fragment71
private theorem fragment73 : CheckedE 7754178323446598 8198799550894344 := .cut 7906011922471928 fragment63 fragment72
private theorem fragment74 : CheckedE 7687491294291791 8198799550894344 := .cut 7754178323446598 fragment56 fragment73
theorem treeE4_1 : CheckedE 7391723212734729 8198799550894344 := .cut 7687491294291791 fragment39 fragment74

end Twelve.Ang
