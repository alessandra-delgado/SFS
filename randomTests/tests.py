"""class Solution:
    def lengthOfLongestSubstring(self, s: str) -> int:
        self.inputString = s
        self.counter = 0
        self.seen = {}
        self.max = 0

        for n in range(len(self.inputString) + 1):   
            if n+1 <= len(self.inputString):
                char = self.inputString[n]
                if char in self.seen:
                    self.seen.clear()
                    self.max = max(self.max, self.counter)
                    self.counter = 0
            
                self.seen[char] = n
                self.counter += 1
            else:
                if char in self.seen:
                    self.seen.clear()
                    self.max = max(self.max, self.counter)
                    self.counter = 0
        return self.max


length = Solution()
print(length.lengthOfLongestSubstring("S"))"""

class Solution:
    def findMedianSortedArrays(self, nums1: list[int], nums2: list[int]) -> float:
        self.len1 = len(nums1)
        self.len2 = len(nums2)
        self.med1
        self.med2
        self.isEven

        if self.len1 % 2 == 0:
            self.med1 = nums1[self.len1 // 2]
        else:
            self.med1 = nums1[(self.len1 // 2) -0.5]


        if self.len2 % 2 == 0:
            self.med2 = nums2[self.len2 // 2]
        else:
            self.med2 = nums2[(self.len2 // 2) -0.5]

        print()