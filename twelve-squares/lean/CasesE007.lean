import Arithmetic

namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem fragment7 : CheckedE 4787856899530900 4797628733752681 := .leaf (by decide +kernel)
private theorem fragment8 : CheckedE 4797628733752681 4807014084296743 := .leaf (by decide +kernel)
private theorem fragment9 : CheckedE 4787856899530900 4807014084296743 := .cut 4797628733752681 fragment7 fragment8
private theorem fragment10 : CheckedE 4807014084296743 4816307781026897 := .leaf (by decide +kernel)
private theorem fragment11 : CheckedE 4816307781026897 4825138608095685 := .leaf (by decide +kernel)
private theorem fragment12 : CheckedE 4807014084296743 4825138608095685 := .cut 4816307781026897 fragment10 fragment11
private theorem fragment13 : CheckedE 4787856899530900 4825138608095685 := .cut 4807014084296743 fragment9 fragment12
private theorem fragment14 : CheckedE 4825138608095685 4833529618581944 := .leaf (by decide +kernel)
private theorem fragment15 : CheckedE 4833529618581944 4841506814586213 := .leaf (by decide +kernel)
private theorem fragment16 : CheckedE 4825138608095685 4841506814586213 := .cut 4833529618581944 fragment14 fragment15
private theorem fragment17 : CheckedE 4841506814586213 4849086708836361 := .leaf (by decide +kernel)
private theorem fragment18 : CheckedE 4849086708836361 4856292789942334 := .leaf (by decide +kernel)
private theorem fragment19 : CheckedE 4841506814586213 4856292789942334 := .cut 4849086708836361 fragment17 fragment18
private theorem fragment20 : CheckedE 4825138608095685 4856292789942334 := .cut 4841506814586213 fragment16 fragment19
private theorem fragment21 : CheckedE 4787856899530900 4856292789942334 := .cut 4825138608095685 fragment13 fragment20
private theorem fragment22 : CheckedE 4856292789942334 4863147011619302 := .leaf (by decide +kernel)
private theorem fragment23 : CheckedE 4863147011619302 4869663207715519 := .leaf (by decide +kernel)
private theorem fragment24 : CheckedE 4856292789942334 4869663207715519 := .cut 4863147011619302 fragment22 fragment23
private theorem fragment25 : CheckedE 4869663207715519 4875858048437848 := .leaf (by decide +kernel)
private theorem fragment26 : CheckedE 4875858048437848 4881750406703030 := .leaf (by decide +kernel)
private theorem fragment27 : CheckedE 4869663207715519 4881750406703030 := .cut 4875858048437848 fragment25 fragment26
private theorem fragment28 : CheckedE 4856292789942334 4881750406703030 := .cut 4869663207715519 fragment24 fragment27
private theorem fragment29 : CheckedE 4881750406703030 4887352175034234 := .leaf (by decide +kernel)
private theorem fragment30 : CheckedE 4887352175034234 4892677684282697 := .leaf (by decide +kernel)
private theorem fragment31 : CheckedE 4881750406703030 4892677684282697 := .cut 4887352175034234 fragment29 fragment30
private theorem fragment32 : CheckedE 4892677684282697 4897732757514635 := .leaf (by decide +kernel)
private theorem fragment33 : CheckedE 4897732757514635 4902533596106488 := .leaf (by decide +kernel)
private theorem fragment34 : CheckedE 4902533596106488 4907153934419250 := .leaf (by decide +kernel)
private theorem fragment35 : CheckedE 4897732757514635 4907153934419250 := .cut 4902533596106488 fragment33 fragment34
private theorem fragment36 : CheckedE 4892677684282697 4907153934419250 := .cut 4897732757514635 fragment32 fragment35
private theorem fragment37 : CheckedE 4881750406703030 4907153934419250 := .cut 4892677684282697 fragment31 fragment36
private theorem fragment38 : CheckedE 4856292789942334 4907153934419250 := .cut 4881750406703030 fragment28 fragment37
private theorem fragment39 : CheckedE 4787856899530900 4907153934419250 := .cut 4856292789942334 fragment21 fragment38
private theorem fragment40 : CheckedE 4907153934419250 4911550926299900 := .leaf (by decide +kernel)
private theorem fragment41 : CheckedE 4911550926299900 4915735368280068 := .leaf (by decide +kernel)
private theorem fragment42 : CheckedE 4907153934419250 4915735368280068 := .cut 4911550926299900 fragment40 fragment41
private theorem fragment43 : CheckedE 4915735368280068 4919719578173293 := .leaf (by decide +kernel)
private theorem fragment44 : CheckedE 4919719578173293 4923511191982810 := .leaf (by decide +kernel)
private theorem fragment45 : CheckedE 4915735368280068 4923511191982810 := .cut 4919719578173293 fragment43 fragment44
private theorem fragment46 : CheckedE 4907153934419250 4923511191982810 := .cut 4915735368280068 fragment42 fragment45
private theorem fragment47 : CheckedE 4923511191982810 4927121371147143 := .leaf (by decide +kernel)
private theorem fragment48 : CheckedE 4927121371147143 4930558797597555 := .leaf (by decide +kernel)
private theorem fragment49 : CheckedE 4923511191982810 4930558797597555 := .cut 4927121371147143 fragment47 fragment48
private theorem fragment50 : CheckedE 4930558797597555 4933831737821335 := .leaf (by decide +kernel)
private theorem fragment51 : CheckedE 4933831737821335 4936948062741436 := .leaf (by decide +kernel)
private theorem fragment52 : CheckedE 4936948062741436 4939916788287877 := .leaf (by decide +kernel)
private theorem fragment53 : CheckedE 4933831737821335 4939916788287877 := .cut 4936948062741436 fragment51 fragment52
private theorem fragment54 : CheckedE 4930558797597555 4939916788287877 := .cut 4933831737821335 fragment50 fragment53
private theorem fragment55 : CheckedE 4923511191982810 4939916788287877 := .cut 4930558797597555 fragment49 fragment54
private theorem fragment56 : CheckedE 4907153934419250 4939916788287877 := .cut 4923511191982810 fragment46 fragment55
private theorem fragment57 : CheckedE 4939916788287877 4942743455678285 := .leaf (by decide +kernel)
private theorem fragment58 : CheckedE 4942743455678285 4945436242826080 := .leaf (by decide +kernel)
private theorem fragment59 : CheckedE 4939916788287877 4945436242826080 := .cut 4942743455678285 fragment57 fragment58
private theorem fragment60 : CheckedE 4945436242826080 4948000175901371 := .leaf (by decide +kernel)
private theorem fragment61 : CheckedE 4948000175901371 4950000000000000 := .leaf (by decide +kernel)
private theorem fragment62 : CheckedE 4945436242826080 4950000000000000 := .cut 4948000175901371 fragment60 fragment61
private theorem fragment63 : CheckedE 4939916788287877 4950000000000000 := .cut 4945436242826080 fragment59 fragment62
private theorem fragment64 : CheckedE 4950000000000000 5050000000000000 := .leaf (by decide +kernel)
private theorem fragment65 : CheckedE 5050000000000000 5052399902343750 := .leaf (by decide +kernel)
private theorem fragment66 : CheckedE 4950000000000000 5052399902343750 := .cut 5050000000000000 fragment64 fragment65
private theorem fragment67 : CheckedE 5052399902343750 5054912300109863 := .leaf (by decide +kernel)
private theorem fragment68 : CheckedE 5054912300109863 5057542466521262 := .leaf (by decide +kernel)
private theorem fragment69 : CheckedE 5057542466521262 5060298490505081 := .leaf (by decide +kernel)
private theorem fragment70 : CheckedE 5054912300109863 5060298490505081 := .cut 5057542466521262 fragment68 fragment69
private theorem fragment71 : CheckedE 5052399902343750 5060298490505081 := .cut 5054912300109863 fragment67 fragment70
private theorem fragment72 : CheckedE 4950000000000000 5060298490505081 := .cut 5052399902343750 fragment66 fragment71
private theorem fragment73 : CheckedE 4939916788287877 5060298490505081 := .cut 4950000000000000 fragment63 fragment72
private theorem fragment74 : CheckedE 4907153934419250 5060298490505081 := .cut 4939916788287877 fragment56 fragment73
theorem treeE7_1 : CheckedE 4787856899530900 5060298490505081 := .cut 4907153934419250 fragment39 fragment74

end Twelve.Ang
